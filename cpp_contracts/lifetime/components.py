"""Generate actual source-IR component obligations; never issue a proof verdict."""
import json
import itertools
import hashlib
from pathlib import Path
from .algebra import Reify, Unsupported
from .adapters import BASE_OPERATIONS, installed_adapter

IMPORTS = '''from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌%◌, ◌<◌
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, true, false, cond, not, beq, ◌&&◌, ◌||◌
from std.Path use ◌≡◌, refl
'''
OPERATIONS = ", ".join(BASE_OPERATIONS)

def predicate(node, current, entry, result, *, resolver=None, snapshot=False):
    op=node['op']
    def recur(value, names=current, old=entry, *, at_entry=snapshot):
        return predicate(value,names,old,result,resolver=resolver,snapshot=at_entry)
    if op in {'field','model-call'} and resolver is not None:
        return resolver(node,snapshot)
    if op=='literal':
        if node['type']['kind']=='bool':return 'true' if node['value'] else 'false'
        if not isinstance(node['value'],int) or node['value']<0:raise Unsupported('negative contract arithmetic')
        return str(node['value'])
    if op=='symbol':
        if node['name']=='result':value=result
        else:
            if node['name'] not in current:raise Unsupported('unbound contract parameter')
            value=current[node['name']]
        return f'(not (eqb {value} 0))' if node['type']['kind']=='bool' else value
    if op=='old':return recur(node['value'],entry,entry,at_entry=True)
    if op=='to-math':return recur(node['value'])
    if op=='unary!':return '(not '+recur(node['value'])+')'
    if op=='conditional':return '(cond '+' '.join(recur(node[k]) for k in ('condition','then','otherwise'))+')'
    if 'left' in node and 'right' in node:
        left,right=(recur(node[k]) for k in ('left','right'))
        if op in {'+','*'}:
            value=f'({left} {op} {right})'
            if node.get('domain')=='machine':
                if node['type'].get('signed'):raise Unsupported('signed contract arithmetic needs guards')
                value=f'({value} % {2**node["type"]["bits"]})'
            return value
        if op in {'==','!=','<','<=','>','>='}:
            if op in {'>','>='}:left,right=right,left
            if node['left']['type']['kind']=='bool':
                if op not in {'==','!='}:raise Unsupported('boolean ordering')
                name='beq'
            else:name={'==':'eqb','!=':'eqb','<':'ltb','>':'ltb','<=':'leb','>=':'leb'}[op]
            value=f'({name} {left} {right})'
            return f'(not {value})' if op=='!=' else value
        if op in {'&&','||'}:return f'({left} {op} {right})'
        if op=='==>':return f'((not {left}) || {right})'
    raise Unsupported('contract predicate needs a checked rule: '+op)

def proof_clauses(name, inputs, hypotheses):
    """Cover zero and arbitrary successors; all environmental Nats remain."""
    params=['p'+str(i) for i in range(len(inputs))]
    from .entry import machine_input
    choices=[i for i,data in enumerate(inputs) if not machine_input(data)]
    clauses=[]
    def descend(position,patterns,lemmas):
        if position==len(choices):
            clauses.append(name+' '+' '.join(patterns+hypotheses)+
                ' = simplify_reflexivity (λ witness. simp ('+', '.join(['equal_self',*lemmas])+') (grind only ('+', '.join(hypotheses)+')))');return
        index=choices[position]
        valid=list(patterns);valid[index]='zero';descend(position+1,valid,lemmas)
        valid=list(patterns);valid[index]='(suc failure'+str(index)+')'
        descend(position+1,valid,[*lemmas,'failure_nonzero failure'+str(index)])
    descend(0,params,[])
    return '\n'.join(clauses)+'\n'

def generate_component(ir,profile_id,function_id,contract,contracts,directory,antt_root,*,extra_claims=None,outcome_cases=None,adapter=None,loop_bounds=None):
    """Return emitted input paths and theorem names, never a checked status."""
    from cpp_contracts.verification.strategy import verification_input_fingerprint
    selected=installed_adapter(adapter) if adapter is not None else None
    identity=selected.implementation_identity() if selected else None
    input_fingerprint=verification_input_fingerprint(ir,profile_id,function_id,contract,contracts)
    profile=next((p for p in ir['profiles'] if p['id']==profile_id),None)
    root_function=next((f for f in profile['functions'] if f['id']==function_id),None) if profile else None
    if root_function is None:raise Unsupported('source profile/canonical function is absent')
    from .loops import nodes
    known_loops={node['id'] for function in profile['functions'] for node in nodes(function['body']) if node['op']=='while'}
    if not isinstance(loop_bounds or {},dict) or set(loop_bounds or {})-known_loops:
        raise Unsupported('loop bound does not identify an original canonical while')
    context={'protocol_version':1,'profile_id':profile_id,'function_id':function_id,
        'input_fingerprint':input_fingerprint,'adapter':identity,
        'configuration':json.loads(json.dumps(selected.configuration)) if selected else {},
        'source_revision':ir['source_revision'],'source_root':ir['source_root'],
        'profile_input_fingerprint':profile['input_fingerprint'],
        'observing_contexts':list(root_function['observing_contexts']),
        'source_references':json.loads(json.dumps(root_function['source_references'])),
        'loop_bounds':json.loads(json.dumps(loop_bounds or {})),
        'loop_invariants':json.loads(json.dumps(contract['predicates']['loop-invariant']))}
    algebra_files=selected.algebra_files() if selected else {'Lifetime.antt':Path(__file__).with_name('Lifetime.antt').read_bytes()}
    operations=', '.join(selected.operations) if selected else OPERATIONS
    options={'validator':selected.validate,'implementation':lambda:selected.current_implementation(
        selected_definitions=tuple(ir.get('selected_definitions',[])),native_lifecycle_owners=tuple(ir.get('native_lifecycle_owners',[])))} if selected else {}
    model=(selected.Reifier if selected else Reify)(ir,profile_id,function_id,contracts,context=context,**options)
    function=model.root
    if contracts.get('status')!='passed' or contract.get('status')!='ready':raise Unsupported('contract lint/annotation state is not ready')
    if contract['target_id']!=function_id or contract['profile_id']!=profile_id:raise Unsupported('canonical contract target/profile differs')
    if any(contract[k]!=function[k] for k in ('source_fingerprint','dependency_fingerprint')):raise Unsupported('stale source/contract join')
    if contract['models'] or contract.get('proof'):raise Unsupported('model/handwritten proof needs explicit correspondence')
    predicates=contract['predicates']
    if predicates['ghost']:raise Unsupported('root ownership requires an external memory entry model')
    if not predicates['modifies']:raise Unsupported('explicit external footprint required')
    if model.entry_layout is None and any(p['op']!='empty-footprint' for p in predicates['modifies']):raise Unsupported('nonempty external footprint needs a borrowed entry relation')
    if not predicates['throws']:raise Unsupported('explicit exceptional contract required')
    params=['p'+str(i) for i in range(len(model.inputs))];binders=' '.join(f'({p} : ℕ)' for p in params)
    application=('source_main 'if model.entry_layout is not None else 'source ')+' '.join(params);state='('+application+')'
    entry={p['name']:params[model.parameter_inputs[p['id']]] for p in function['parameters'] if p['id'] in model.parameter_inputs}
    current={p['name']:f'({state} {model.root_bindings[p["id"]].address})' for p in function['parameters'] if p['id'] in model.parameter_inputs}
    from .borrowed import PredicateEntry
    borrowed=PredicateEntry(model,params,state) if model.entry_layout is not None else None
    resolver=borrowed.resolve if borrowed else None
    def conjunction(kind,names,result):return ' && '.join(predicate(p,names,entry,result,resolver=resolver,snapshot=kind=='requires') for p in predicates[kind]) or 'true'
    pre=conjunction('requires',entry,'0');post=conjunction('ensures',current,f'({state} 1)')
    typed=[p for p in predicates['throws'] if 'exception_type' in p]
    if typed:
        if len(predicates['throws'])!=1:raise Unsupported('multiple typed exceptional clauses need an agreed alternative rule')
        clause=typed[0];type_=clause['exception_type'];model.scalar(type_)
        tag=model.exception_types.get(json.dumps(type_,sort_keys=True))
        payload=predicate(clause,{**current,'exception':f'({state} 1)'},entry,'0')
        throws='false' if tag is None else f'(eqb ({state} 3) {tag} && ({payload}))'
    else:
        if any(p['op']!='literal' or type(p['value']) is not bool for p in predicates['throws']):raise Unsupported('untyped exceptional predicate needs another dispatch rule')
        throws='true' if all(p['value'] for p in predicates['throws']) else 'false'
    clean=' && '.join(f'eqb ({state} {address+3}) 0' for address in model.allocations) or 'true'
    claims={'source_contract':f'(not (eqb ({state} 0) 4) && not (eqb ({state} 0) 6) && not (eqb ({state} 0) 5) && ((not (eqb ({state} 0) 1)) || ({post})) && ((not (eqb ({state} 0) 2)) || {throws}))',
        'safety':f'(not (eqb ({state} 0) 4) && not (eqb ({state} 0) 6))',
        'ownership_cleanup':f'(not (eqb ({state} 0) 5) && (eqb ({state} 0) 3 || ({clean})))'}
    if model.loops:
        claims['loop_bound_complete']=f'not (eqb ({state} 0) 7)'
        claims['source_contract']='('+claims['source_contract']+' && '+claims['loop_bound_complete']+')'
    if borrowed:
        claims['external_footprint']=borrowed.footprint(predicates['modifies'])
        claims.update(borrowed.getter_claims())
        # Development relation only. Production strategy refuses source
        # certification until the separately reported caller/world VCs exist.
        numeric=model.ordinary_complete_relation
        claims['ordinary_source_contract_candidate']='((not ('+numeric+')) || ('+claims['source_contract']+'))'
        claims['ordinary_safety_candidate']='((not ('+numeric+')) || ('+claims['safety']+'))'
    if outcome_cases is not None:claims["expected_outcomes"]=expected_outcomes(model,params,state,outcome_cases)
    if extra_claims:
        additional=extra_claims(model,params,state)
        if not isinstance(additional,dict) or set(additional)&set(claims):raise Unsupported('extra claims cannot replace required component obligations')
        claims.update(additional)
    environment='0'
    for i,p in reversed(list(enumerate(params))):environment=f'cond (eqb index {i}) {p} ({environment})'
    encoded=model.encoded()
    if borrowed:
        borrowed.finalize()
        params=['p'+str(i) for i in range(len(model.inputs))]
        binders=' '.join(f'({p} : ℕ)' for p in params)
        environment='0'
        for i,p in reversed(list(enumerate(params))):environment=f'cond (eqb index {i}) {p} ({environment})'
    if not isinstance(encoded,str) or not encoded:raise Unsupported('adapter encoder must emit an actual algebra term')
    if model.loops:
        algebra_files={**algebra_files,'Loops.antt':Path(__file__).with_name('Loops.antt').read_bytes()}
    declarations=''.join('pub mod '+Path(name).stem+'\n' for name in sorted(algebra_files))
    loop_imports='from cpp_contracts_checked.Loops use unroll, Trace, loop_step, test_condition, unroll_adequate\n' if model.loops else ''
    specification=IMPORTS+declarations+'from cpp_contracts_checked.Lifetime use '+operations+'\n'+loop_imports+'\nabbrev pub program : Code\nprogram = '+encoded+'\n'
    if borrowed:
        specification+=borrowed.declarations(environment)
    else:
        specification+='\nabbrev pub source : '+'ℕ → '*len(params)+'(ℕ → ℕ)\nsource '+' '.join(params)+' = run program (λ index. '+environment+') (λ _. 0)\n'
    from .entry import machine_input
    ranges=[f'{p} < {2**data["type"]["bits"]}' for p,data in zip(params,model.inputs) if machine_input(data)]
    hypotheses=['h'+str(i) for i,data in enumerate(model.inputs) if machine_input(data)]+['pre']
    loop_names=', '.join('loop_'+str(i)+'_'+part for i in range(len(model.loops)) for part in ('entry','result'))
    obligations=IMPORTS+'pub mod ProofLemmas\nfrom obligations.ProofLemmas use equal_self, failure_nonzero, simplify_reflexivity\nfrom cpp_contracts_checked use source'+(', '+loop_names if loop_names else '')+'\n'
    if model.loops:
        obligations+=loop_imports+'from cpp_contracts_checked.Lifetime use '+operations+'\n'
    if borrowed:obligations+=borrowed.imports()
    obligations+='\n'
    for name,claim in claims.items():
        obligations+=name+' : '+(binders+' → ' if binders else '')+' → '.join(ranges+[f'({pre}) ≡ true',f'({claim}) ≡ true'])+'\n'+proof_clauses(name,model.inputs,hypotheses)+'\n'
    if borrowed:obligations+=borrowed.frame_obligation(ranges,hypotheses,pre)
    from .loops import declarations as loop_declarations
    loop_spec,loop_proofs,loop_theorems=loop_declarations(model,ranges,hypotheses,pre,proof_clauses)
    specification+=loop_spec
    obligations+=loop_proofs
    root=Path(directory);modules={'std':str(Path(antt_root).resolve()/'lib'),'native':str(Path(antt_root).resolve()/'lib/native')}
    files={'specification/src/Lib.antt':specification,
        **{'specification/src/'+name:content.decode('utf-8') for name,content in algebra_files.items()},
        'specification/antt-project.json':json.dumps({'name':'cpp_contracts_checked','mounts':modules,'native-extensions':['nat']}),
        'antt/src/Lib.antt':obligations,'antt/src/ProofLemmas.antt':Path(__file__).with_name('ProofLemmas.antt').read_text(),
        'antt/antt-project.json':json.dumps({'name':'obligations','mounts':{**modules,'cpp_contracts_checked':'../specification'},'native-extensions':['nat']}),
        'specification/inputs/ir.json':json.dumps(ir,sort_keys=True,indent=2),'specification/inputs/contracts.json':json.dumps(contracts,sort_keys=True,indent=2),
        'specification/inputs/encoding.json':json.dumps({'inputs':model.inputs,'origins':model.origins,'records':model.record_layout(),
            'root_bindings':{name:binding.address for name,binding in model.root_bindings.items()},'call_bindings':model.call_bindings,
            'allocations':model.allocations,'exception_types':model.exception_types,'program':model.program,'encoded':encoded,'context':context,
            'borrowed_entry':borrowed.encoding() if borrowed else None,
            'loops':model.loops},indent=2)}
    if borrowed:
        from .admissibility import SIDECAR, contract_obligations
        files[SIDECAR]=json.dumps(contract_obligations(model.entry_analysis,contract,observations=model.observations),sort_keys=True,indent=2)
    from .correspondence import compiler_correspondence
    files['specification/inputs/compiler-correspondence.json'] = json.dumps(
        compiler_correspondence(ir,profile_id,function_id),sort_keys=True,indent=2)
    if selected:files['specification/inputs/adapter.json']=json.dumps(identity,sort_keys=True,indent=2)
    if (input_fingerprint!=verification_input_fingerprint(ir,profile_id,function_id,contract,contracts)
            or model.context!=context or (selected and (identity!=selected.implementation_identity()
                or identity['algebra_files']!={name:hashlib.sha256(content).hexdigest() for name,content in algebra_files.items()}))):
        raise Unsupported('component adapter or actual source inputs changed during generation')
    for name,content in files.items():
        path=root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    return tuple(files),(*('obligations.'+name for name in claims),*(('obligations.borrowed_frame',)if borrowed else ()),*loop_theorems)


def generate_counterevidence(project, contract, expected_status, *, source_arguments=(), require_leak=False):
    """Emit a concrete guard/ownership counter-obligation, without a verdict.

    Environmental failures are disabled in this witness. Full semantic
    correspondence remains necessary before a source-level violated outcome.
    """
    project=Path(project);encoding=json.loads((project/'specification/inputs/encoding.json').read_text())
    if encoding.get('borrowed_entry'):
        raise Unsupported('borrowed counterevidence needs an explicit typed receiver-state witness')
    source_inputs=[d for d in encoding['inputs'] if d['kind']=='source-parameter']
    if len(source_arguments)!=len(source_inputs):raise Unsupported('counterexample argument count differs')
    if expected_status not in {1,4,5}:raise Unsupported('counterexample needs guard/ownership failure')
    values=[];ranges=[];entry={};index=0
    for data in encoding['inputs']:
        if data['kind']=='source-parameter':
            value=source_arguments[index];index+=1
            if type(value) is not int or not 0<=value<2**data['type']['bits']:raise Unsupported('counterexample outside machine domain')
            entry[data['name']]=str(value);ranges.append(f'ltb {value} {2**data["type"]["bits"]}')
        else:value=0
        values.append(value)
    pre=' && '.join(predicate(p,entry,entry,'0') for p in contract['predicates']['requires']) or 'true'
    application='source '+' '.join(str(v) for v in values);claim=f'eqb (({application}) 0) {expected_status}'
    if require_leak:
        if not encoding['allocations']:raise Unsupported('counterexample has no allocation')
        claim+=' && ('+' || '.join(f'eqb (({application}) {a+3}) 1' for a in encoding['allocations'])+')'
    elif expected_status==1:raise Unsupported('normal status alone is not counterevidence')
    claim=' && '.join(ranges+[pre,claim]);root=project/'negative'
    if root.exists():raise Unsupported('counterevidence directory must be fresh')
    root.mkdir();mounts=json.loads((project/'antt/antt-project.json').read_text())['mounts'];mounts['cpp_contracts_checked']='../specification'
    (root/'antt-project.json').write_text(json.dumps({'name':'counterevidence','mounts':mounts,'native-extensions':['nat']}))
    (root/'src').mkdir()
    (root/'src/Lib.antt').write_text(IMPORTS+'from cpp_contracts_checked use source\n\nchecked_lifetime_counterexample : ('+claim+') ≡ true\nchecked_lifetime_counterexample = refl\n')
    (root/'arguments.json').write_text(json.dumps({'source_arguments':list(source_arguments),'environmental_choices':values[len(source_inputs):],'expected_status':expected_status,'require_leak':require_leak},indent=2))
    return root


def expected_outcomes(model, params, state, cases):
    """Fully cover environmental choices with checked expectations, not axioms."""
    from .entry import machine_input
    choices=[i for i,data in enumerate(model.inputs) if not machine_input(data) and data['kind']!='proof-observation-selector']
    if len(choices)>8:raise Unsupported('outcome enumeration needs a smaller case algebra')
    if not isinstance(cases,(list,tuple)) or not cases:raise Unsupported('expected outcomes must be nonempty')
    required=set(itertools.product((0,1),repeat=len(choices)));seen=set();claims=[]
    entry={parameter['name']:params[model.parameter_inputs[parameter['id']]]
           for parameter in model.root['parameters']if parameter['id']in model.parameter_inputs}
    for case in cases:
        if not isinstance(case,dict) or set(case)-{'choices','kind','value','exception_type'}:raise Unsupported('invalid outcome case fields')
        vector=case.get('choices')
        if not isinstance(vector,(list,tuple)) or len(vector)!=len(choices) or any(type(v) is not int or v not in (0,1) for v in vector):raise Unsupported('outcome choices must match exact environmental slots')
        vector=tuple(vector)
        if vector in seen:raise Unsupported('duplicate outcome choice')
        seen.add(vector);kind=case.get('kind')
        if kind not in {'normal','exception','terminate'}:raise Unsupported('invalid expected outcome kind')
        claim=f'eqb ({state} 0) '+str({'normal':1,'exception':2,'terminate':3}[kind])
        if kind=='normal' and 'value' not in case:raise Unsupported('normal outcome needs exact value')
        if 'value' in case:
            value=case['value']
            if type(value) is int and value>=0:rendered=str(value)
            elif isinstance(value,dict) and set(value)=={'entry'} and value['entry'] in entry:rendered=entry[value['entry']]
            else:raise Unsupported('outcome value must be a nonnegative literal or exact entry parameter')
            if kind=='terminate':raise Unsupported('termination has no guaranteed value')
            claim+=f' && eqb ({state} 1) {rendered}'
        if kind=='exception':
            key=json.dumps(case.get('exception_type'),sort_keys=True)
            if key not in model.exception_types:raise Unsupported('expected exception type has no source occurrence')
            claim+=f' && eqb ({state} 3) {model.exception_types[key]}'
        elif 'exception_type' in case:raise Unsupported('exception type belongs only to exceptions')
        condition=' && '.join((f'eqb {params[index]} 0' if value==0 else f'not (eqb {params[index]} 0)')
                             for index,value in zip(choices,vector)) or 'true'
        claims.append(f'((not ({condition})) || ({claim}))')
    if seen!=required:raise Unsupported('expected outcomes must cover every environmental choice')
    return '('+' && '.join(claims)+')'
