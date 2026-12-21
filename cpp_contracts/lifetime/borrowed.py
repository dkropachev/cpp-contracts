"""Borrowed-entry specifications and explicit, unchecked proof obligations.

Every getter observation retains its actual source Code. The independent target
executes that body on the corresponding entry/exit snapshot as another universal
selector case. No model's pending contract supplies an axiom.
"""
from .algebra import Unsupported, code, expr, lit, equal, serialize
from .entry import static_store_bound


class PredicateEntry:
    def __init__(self, model, params, state):
        self.model, self.params, self.state = model, params, state
        self.call = ' '.join(params)
        self.entry = '(entry_state '+self.call+')'
        self.environment = '(source_inputs '+self.call+')'
        self.input_count = len(model.inputs)
        self.accesses = []

    def binding(self, node):
        if node['op'] == 'symbol':
            parameter = next((p for p in self.model.root['parameters'] if p['name'] == node['name']), None)
            if parameter is None or parameter['id'] not in self.model.entry_bindings:
                raise Unsupported('external predicate lacks its exact borrowed parameter')
            binding = self.model.entry_bindings[parameter['id']]
            if node['type'].get('id') != binding.type['id']:
                raise Unsupported('external predicate record identity differs')
            return binding
        if node['op'] == 'field':
            parent = self.binding(node['base'])
            descriptor = next((f for f in parent.type['fields'] if f['name'] == node['name']), None)
            wanted=node['type']; actual=descriptor['type']if descriptor else {}
            keys=('kind','id')if actual.get('kind')=='record'else ('kind','bits','signed')
            if descriptor is None or any(actual.get(k)!=wanted.get(k)for k in keys):
                raise Unsupported('external predicate field is not its typed source declaration')
            return parent.fields[descriptor['name']]
        raise Unsupported('external footprint needs a canonical record field path')

    def resolve(self, node, at_entry):
        memory = self.entry if at_entry else self.state
        if node['op'] == 'field':
            binding = self.binding(node)
            if binding.fields is not None:
                raise Unsupported('record-valued field needs another predicate rule')
            self.accesses.append((memory,binding.address,at_entry))
            value = f'({memory} {binding.address})'
        elif node['op'] == 'model-call':
            observed = self.model.observe_getter(node, entry=at_entry)
            observed['node'] = node
            value = '(eval '+serialize(observed['value'])+' '+self.environment+' '+memory+')'
        else:
            raise Unsupported('named predicate still needs an explicit checked interpretation')
        return '(not (eqb '+value+' 0))' if node['type']['kind'] == 'bool' else value

    def footprint(self, clauses):
        allowed = set()
        for clause in clauses:
            if clause['op'] == 'empty-footprint':
                if len(clauses) != 1:
                    raise Unsupported('empty footprint cannot be mixed with external locations')
                continue
            binding = self.binding(clause)
            if binding.fields is not None:
                raise Unsupported('record-valued modifies needs an explicit lifetime footprint')
            # Writes may initialize the named scalar, but cannot destroy it.
            allowed.update((binding.address, binding.address+2))
        self.allowed = sorted(allowed)
        conditions = []
        for record in self.model.entry_bindings.values():
            for binding in [record, *self.model.members(record)]:
                for offset in range(4):
                    address = binding.address+offset
                    if address not in allowed:
                        conditions.append(f'eqb ({self.state} {address}) ({self.entry} {address})')
        return ' && '.join(conditions) or 'true'

    def getter_claims(self):
        claims = {}
        if self.accesses:
            defined=[]
            for memory,address,at_entry in dict.fromkeys(self.accesses):
                reachable='true'if at_entry else f'eqb ({self.state} 0) 1'
                valid=' && '.join(f'not (eqb ({memory} {address+offset}) 0)'for offset in (1,2,3))
                defined.append(f'((not ({reachable})) || ({valid}))')
            claims['predicate_definedness']=' && '.join(defined)
        for index, observation in enumerate(self.model.observations):
            memory = self.entry if observation['entry'] else self.state
            observed = '(source_observer_'+str(index)+' '+self.call+')'
            reachable = 'true' if observation['entry'] else f'eqb ({self.state} 0) 1'
            value = '(eval '+serialize(observation['value'])+' '+self.environment+' '+memory+')'
            claims[f'getter_{index}_normal'] = f'((not ({reachable})) || eqb ({observed} 0) 1)'
            claims[f'getter_{index}_value'] = f'((not ({reachable})) || eqb ({observed} 1) {value})'
            same = []
            for record in self.model.entry_bindings.values():
                for binding in [record, *self.model.members(record)]:
                    for offset in range(4):
                        address = binding.address+offset
                        same.append(f'eqb ({observed} {address}) ({memory} {address})')
            claims[f'getter_{index}_pure'] = f'((not ({reachable})) || ('+(' && '.join(same) or 'true')+'))'
        return claims

    def finalize(self):
        if len(self.model.inputs) != self.input_count:
            raise Unsupported('read-only getter unexpectedly added environmental inputs')
        programs = []
        for observation in self.model.observations:
            prefix = self.model.entry_program if observation['entry'] else self.model.program
            programs.append(code('cleanup',prefix,observation['program']))
        self.programs = programs
        selected = self.model.program
        for index in reversed(range(len(programs))):
            selected = code('branch', equal(expr('input',self.model.observation_input),lit(index+1)),
                            programs[index],selected)
        self.verification_program = selected
        self.frame = static_store_bound(selected,self.model.next_address)

    def declarations(self, environment):
        params = self.call
        arity = 'ℕ → '*len(self.params)
        store = arity+'(ℕ → ℕ)'
        memory = f'(λ index. cond (ltb index {self.model.next_address}) 0 p{self.model.frame_input})'
        prefix = 'from cpp_contracts_checked.Lifetime use eval\n'
        prefix += '\nabbrev pub ordinary_complete_candidate : '+arity+'Bool\n'
        prefix += 'ordinary_complete_candidate '+params+' = '+self.model.ordinary_complete_relation+'\n'
        prefix += f'\nabbrev pub source_inputs : {store}\nsource_inputs {params} = λ index. {environment}\n'
        prefix += f'\nabbrev pub entry_program : Code\nentry_program = {serialize(self.model.entry_program)}\n'
        prefix += f'\nabbrev pub entry_state : {store}\nentry_state {params} = run entry_program (source_inputs {params}) {memory}\n'
        prefix += f'\nabbrev pub source_main : {store}\nsource_main {params} = run program (source_inputs {params}) {memory}\n'
        for index, program in enumerate(self.programs):
            prefix += f'\nabbrev pub observer_program_{index} : Code\nobserver_program_{index} = {serialize(program)}\n'
            prefix += f'\nabbrev pub source_observer_{index} : {store}\nsource_observer_{index} {params} = run observer_program_{index} (source_inputs {params}) {memory}\n'
        prefix += f'\nabbrev pub verification_program : Code\nverification_program = {serialize(self.verification_program)}\n'
        prefix += f'\nabbrev pub source : {store}\nsource {params} = run verification_program (source_inputs {params}) {memory}\n'
        prefix += f'\nabbrev pub source_framed : {arity}(ℕ → ℕ) → (ℕ → ℕ)\n'
        prefix += f'source_framed {params} frame = run verification_program (source_inputs {params}) (λ index. cond (ltb index {self.model.next_address}) 0 (frame index))\n'
        return prefix

    def imports(self):
        names = ['source_main','entry_state','source_inputs','source_framed']
        names.extend('source_observer_'+str(i) for i in range(len(self.programs)))
        return 'from cpp_contracts_checked use '+', '.join(names)+'\nfrom cpp_contracts_checked.Lifetime use eval, '+', '.join(('Expr','literal','cell','add','subtract','multiply','equal','less','less_equal','both','either','negate','nonzero','convert','select','input'))+'\n'

    def frame_obligation(self, ranges, hypotheses, precondition):
        from .fullstate import successor
        bound = self.model.next_address
        binders = ' '.join(f'({p} : ℕ)' for p in self.params)
        statement = f'source_framed {self.call} frame index ≡ cond (ltb index {bound}) (source {self.call} index) (frame index)'
        result = '\nborrowed_frame : '+binders+' → (frame : ℕ → ℕ) → (index : ℕ) → '+' → '.join([*ranges,f'({precondition}) ≡ true',statement])+'\n'
        # All selectors, including arbitrary unbounded successors, remain goals.
        for index in range(bound+1):
            selector = successor(index) if index < bound else successor(bound,'tail')
            arguments = [*self.params,'frame',selector,*hypotheses]
            result += 'borrowed_frame '+' '.join(arguments)+' = grind only ('+', '.join(hypotheses)+')\n'
        return result

    def encoding(self):
        return {'entry_admissibility':self.model.entry_analysis,'layout':self.model.entry_layout,'frame_input':self.model.frame_input,
                'observation_input':self.model.observation_input,'allowed_external_cells':self.allowed,
                'frame':self.frame,'verification_program':self.verification_program,
                'observations':[{'target':o['target'],'entry':o['entry'],'node':o['node'],
                    'program':o['program'],'value':o['value'],'guard':o['guard'],
                    'receiver':o['receiver'],'expression_source':o['expression_source']} for o in self.model.observations],
                'status':'obligations emitted; no checked verdict'}
