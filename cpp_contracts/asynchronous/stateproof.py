"""Candidate intermediate-state equalities checked against the unchanged Code.

This module emits proof obligations. Its reductions are not trusted semantics:
all primitive and composed states must elaborate and pass both actual kernels.
"""
from cpp_contracts.lifetime.algebra import Unsupported, serialize


def number(value):
    return ('number', value)


def term(op, *args):
    if op == 'eqb' and args[0] == args[1]: return number(1)
    if op == 'truth' and args[0][0] in {'eqb','ltb','leb','and','or','not','truth'}: return args[0]
    if op == 'if':
        if args[1]==args[2]:return args[1]
        if args[0][0]=='number':return args[1] if args[0][1] else args[2]
    if op == 'truth' and args[0][0] == 'suc': return number(1)
    if op == 'truth' and args[0][0] == 'number': return number(int(args[0][1] != 0))
    if op == 'not' and args[0][0] == 'number': return number(int(not args[0][1]))
    if op in {'and', 'or'}:
        a, b = args
        if a[0] == 'number': return b if bool(a[1]) == (op == 'and') else a
        if b[0] == 'number': return a if bool(b[1]) == (op == 'and') else b
    if all(a[0] == 'number' for a in args):
        values = [a[1] for a in args]
        if op == 'add': return number(sum(values))
        if op == 'sub': return number(max(0, values[0] - values[1]))
        if op == 'mul': return number(values[0] * values[1])
        if op == 'mod': return number(values[0] % values[1])
        if op in {'eqb', 'ltb', 'leb'}:
            return number(int({'eqb': values[0] == values[1], 'ltb': values[0] < values[1], 'leb': values[0] <= values[1]}[op]))
    if op == 'add' and args[1] == number(0): return args[0]
    if op == 'add' and args[0] == number(0): return args[1]
    if op == 'mod' and args[0][0] == 'mod' and args[0][2] == args[1]: return args[0]
    return (op, *args)


def natural(value):
    op, *args = value
    if op == 'number': return str(args[0])
    if op == 'variable': return args[0]
    if op == 'suc': return '(suc ' + natural(args[0]) + ')'
    if op in {'add', 'sub', 'mul', 'mod'}:
        return '(' + natural(args[0]) + ' ' + {'add': '+', 'sub': '-', 'mul': '*', 'mod': '%'}[op] + ' ' + natural(args[1]) + ')'
    if op in {'eqb', 'ltb', 'leb'}: return '(bit (' + op + ' ' + ' '.join(map(natural,args)) + '))'
    if op == 'truth': return '(bit (truth ' + natural(args[0]) + '))'
    if op == 'if': return '(cond (truth '+natural(args[0])+') '+natural(args[1])+' '+natural(args[2])+')'
    if op == 'not': return '(bit (not (truth ' + natural(args[0]) + ')))'
    if op in {'and','or'}: return '(bit (truth ' + natural(args[0]) + ' ' + ('&&' if op=='and' else '||') + ' truth ' + natural(args[1]) + '))'
    raise Unsupported('no proof candidate syntax for ' + op)


class States:
    def __init__(self, program, inputs, vector, *, label='state_case', needed=None):
        self.program, self.inputs, self.vector, self.label = program, inputs, vector, label
        if len(vector) != sum(item['kind'] != 'source-parameter' for item in inputs):
            raise Unsupported('incomplete environmental decoder vector')
        self.variables = ['p'+str(i) for i in range(len(inputs))]
        self.environment = [('variable',name) for name in self.variables]
        self.choice_values=dict(zip((i for i,item in enumerate(inputs) if item['kind']!='source-parameter'),vector))
        self.needed=None if needed is None else set(needed)
        self.used=set()
        self.ranges=[('p'+str(i),2**item['type']['bits']) for i,item in enumerate(inputs) if item['kind']=='source-parameter']
        self.hypotheses=['h'+str(i) for i,item in enumerate(inputs) if item['kind']=='source-parameter']
        self.premises=[name+' < '+str(bound) for name,bound in self.ranges]
        for i in sorted(self.choice_values if needed is None else needed):
            self.hypotheses.append('choice'+str(i))
            self.premises.append('eqb p'+str(i)+' 0 ≡ '+('false' if self.choice_values[i] else 'true'))
        self.declarations=[]; self.states={}; self.codes={}; self.count=0; self.aux_count=0
        self.binders=' '.join('('+name+' : ℕ)' for name in self.variables)
        self.arguments=' '.join(self.variables)
        env='0'
        for i,value in reversed(list(enumerate(self.environment))):env='cond (eqb index '+str(i)+') '+natural(value)+' ('+env+')'
        self.env='(λ index. '+env+')'

    def application(self, name):return '('+name+(' '+self.arguments if self.arguments else '')+')'

    def memory(self, state):
        key=repr(sorted(state.items()))
        if key not in self.states:
            name=self.label+'_memory_'+str(len(self.states));self.states[key]=name
            value='0'
            for address, data in reversed(sorted(state.items())):
                if data != number(0):value='cond (eqb index '+str(address)+') '+natural(data)+' ('+value+')'
            self.declarations += ['abbrev '+name+' : '+'ℕ → '*len(self.variables)+'(ℕ → ℕ)',name+(' '+self.arguments if self.arguments else '')+' = λ index. '+value]
        return self.application(self.states[key])

    def code(self, code):
        key=repr(code)
        if key not in self.codes:
            name=self.label+'_code_'+str(len(self.codes));self.codes[key]=name
            self.declarations += ['abbrev '+name+' : Code',name+' = '+serialize(code)]
        return self.codes[key]

    def eval(self, e, s):
        op,*a=e
        if op=='literal':return number(a[0])
        if op=='input':return self.environment[a[0]]
        if op=='cell':
            address=self.eval(a[0],s)
            if address[0]!='number':raise Unsupported('candidate has unresolved source pointer')
            return s.get(address[1],number(0))
        if op in {'add','subtract','multiply'}:
            modulus,left,right=a;left,right=self.eval(left,s),self.eval(right,s)
            value=term({'add':'add','subtract':'sub','multiply':'mul'}[op],
                       term('add',left,number(modulus)) if op=='subtract' else left,right)
            return term('mod',value,number(modulus))
        if op=='convert':
            value=self.eval(a[1],s)
            if value[0]=='variable' and any(value[1]==name and bound<=a[0] for name,bound in self.ranges):return value
            return term('mod',value,number(a[0]))
        if op in {'equal','less','less_equal'}:return term({'equal':'eqb','less':'ltb','less_equal':'leb'}[op],*(self.eval(v,s) for v in a))
        if op in {'both','either'}:return term('and' if op=='both' else 'or',*(self.truth(self.eval(v,s)) for v in a))
        if op in {'nonzero','negate'}:
            value=self.truth(self.eval(a[0],s))
            return value if op=='nonzero' else term('not',value)
        if op=='select':return term('if',self.truth(self.eval(a[0],s)),self.eval(a[1],s),self.eval(a[2],s))
        raise Unsupported('candidate expression unsupported: '+op)

    def truth(self, value):
        if value[0]=='variable' and value[1].startswith('p') and value[1][1:].isdigit():
            index=int(value[1][1:])
            if index in self.choice_values:
                self.used.add(index)
                if self.needed is not None and index not in self.needed:
                    raise Unsupported('proof candidate changed its demanded environmental classes')
                return number(self.choice_values[index])
        return term('truth',value)

    def condition(self,e,s):
        value=self.truth(self.eval(e,s))
        if value[0]!='number':raise Unsupported('candidate cannot decide source branch without a stronger assumption: '+repr(value))
        return bool(value[1])

    def fact(self, statement, body, *, function=False):
        name=self.label+'_fact_'+str(self.aux_count);self.aux_count+=1
        telescope=(self.binders+' → ' if self.binders else '')+''.join(premise+' → ' for premise in self.premises)
        args=' '.join([*self.variables,*self.hypotheses])
        tactic='grind'+(' only ('+', '.join(self.hypotheses)+')' if self.hypotheses else '')
        self.declarations += [name+' : '+telescope+statement,
                              name+(' '+args if args else '')+' = '+(body or ('fun_ext (λ index. '+tactic+')' if function else tactic))]
        return name+(' '+args if args else '')

    def run(self,c,s):
        op,*a=c;before=dict(s); proofs=[]
        if op=='skip':after=s
        elif op=='sequence':
            middle,first=self.run(a[0],s);proofs.append(first)
            if middle.get(0,number(0)) == number(0):after,second=self.run(a[1],middle);proofs.append(second)
            else:after=middle
        elif op=='write':
            address=self.eval(a[0],s)
            if address[0]!='number':raise Unsupported('candidate writes unresolved pointer')
            after={**s,address[1]:self.eval(a[1],s)}
        elif op in {'require','pointer_guard','assertion'}:
            after=s if self.condition(a[0],s) else {**s,0:number({'require':4,'pointer_guard':6,'assertion':5}[op])}
        elif op=='branch':
            condition=self.truth(self.eval(a[0],s))
            if condition[0]=='number':
                after,child=self.run(a[1] if condition[1] else a[2],s);proofs.append(child)
            else:
                yes,child=self.run(a[1],s);proofs.append(child)
                no,child=self.run(a[2],s);proofs.append(child)
                after={i:term('if',condition,yes.get(i,number(0)),no.get(i,number(0))) for i in yes.keys()|no.keys()}
        elif op=='finish':after={**s,0:number(a[0]),1:self.eval(a[1],s),3:self.eval(a[2],s)}
        elif op=='cleanup':
            saved,child=self.run(a[0],s);proofs.append(child);status=saved.get(0,number(0))
            if status[0]!='number':raise Unsupported('unresolved cleanup status')
            after=saved
            if status[1]<=2:
                cleaned,child=self.run(a[1],{**saved,0:number(0)});proofs.append(child)
                new=cleaned.get(0,number(0))
                if new==number(0):after={**cleaned,**{i:saved.get(i,number(0)) for i in range(4)}}
                elif status==number(2) and new==number(2):after={**cleaned,0:number(3)}
                else:after=cleaned
        elif op in {'invoke','nonthrowing','recover'}:
            current,child=self.run(a[0],s);proofs.append(child);status=current.get(0,number(0));after=current
            if op=='invoke':
                if status==number(1):after={**current,0:number(0),a[1]:current.get(1,number(0))}
                elif status==number(0):after={**current,a[1]:number(0)}
            elif op=='nonthrowing' and status==number(2):after={**current,0:number(3)}
            elif op=='recover' and status==number(2):after,child=self.run(a[1],{**current,0:number(0)});proofs.append(child)
        else:raise Unsupported('candidate statement unsupported: '+op)
        after={i:v for i,v in after.items() if v!=number(0)}
        old,new=self.memory(before),self.memory(after);code=self.code(c)
        name=self.label+'_step_'+str(self.count);self.count+=1
        statement='run '+code+' '+self.env+' '+old+' ≡ '+new
        # Apply generic checked equations with abstract stores/codes. Rewriting
        # inside a huge concrete goal would unfold unrelated callee state.
        def app(rule,args):return rule+' '+' '.join('('+v+')' for v in args)
        def normalized(formula, partial):
            equality=self.fact(formula+' ≡ '+new,'',function=True)
            return '('+partial+') ∙ ('+equality+')'
        args=[self.env,old]
        if op=='sequence':
            m=self.memory(middle)
            running=middle.get(0,number(0))==number(0)
            guard=self.fact('eqb ('+m+' 0) 0 ≡ '+('true' if running else 'false'),'')
            body=app('sequence_go' if running else 'sequence_stop',
                [self.code(a[0]),self.code(a[1]),*args,m,*([new] if running else []),proofs[0],guard,*([proofs[1]] if running else [])])
        elif op=='branch':
            expr=serialize(a[0]); condition=self.truth(self.eval(a[0],s))
            if condition[0]=='number':
                guard=self.fact('truth (eval '+expr+' '+self.env+' '+old+') ≡ '+('true' if condition[1] else 'false'),'')
                body=app('branch_yes' if condition[1] else 'branch_no',[expr,self.code(a[1]),self.code(a[2]),*args,new,guard,proofs[0]])
            else:
                y,n=self.memory(yes),self.memory(no)
                partial=app('branch_both',[expr,self.code(a[1]),self.code(a[2]),*args,y,n,*proofs])
                body=normalized('cond (truth (eval '+expr+' '+self.env+' '+old+')) '+y+' '+n,partial)
        elif op=='cleanup':
            saved_mem=self.memory(saved)
            active=saved.get(0,number(0))[1]<=2
            guard=self.fact('leb ('+saved_mem+' 0) 2 ≡ '+('true' if active else 'false'),'')
            if active:
                reset=self.memory({**saved,0:number(0)});cleaned_mem=self.memory(cleaned)
                resetting=self.fact('control '+saved_mem+' 0 ≡ '+reset,'',function=True)
                partial=app('cleanup_go',[self.code(a[0]),self.code(a[1]),*args,saved_mem,reset,cleaned_mem,proofs[0],guard,resetting,proofs[1]])
                body=normalized('after_cleanup '+saved_mem+' '+cleaned_mem,partial)
            else:body=app('cleanup_stop',[self.code(a[0]),self.code(a[1]),*args,saved_mem,proofs[0],guard])
        elif op in {'invoke','nonthrowing','recover'}:
            current_mem=self.memory(current)
            if op=='invoke':
                dest=str(a[1]);partial=app('invoke_equal',[self.code(a[0]),dest,*args,current_mem,proofs[0]])
                formula='cond (eqb ('+current_mem+' 0) 1) (put (control '+current_mem+' 0) '+dest+' ('+current_mem+' 1)) (cond (eqb ('+current_mem+' 0) 0) (put '+current_mem+' '+dest+' 0) '+current_mem+')'
                body=normalized(formula,partial)
            elif op=='nonthrowing':
                partial=app('nonthrowing_equal',[self.code(a[0]),*args,current_mem,proofs[0]])
                body=normalized('cond (eqb ('+current_mem+' 0) 2) (control '+current_mem+' 3) '+current_mem,partial)
            else:
                caught=current.get(0,number(0))==number(2)
                guard=self.fact('eqb ('+current_mem+' 0) 2 ≡ '+('true' if caught else 'false'),'')
                if caught:
                    reset=self.memory({**current,0:number(0)})
                    resetting=self.fact('control '+current_mem+' 0 ≡ '+reset,'',function=True)
                    body=app('recover_go',[self.code(a[0]),self.code(a[1]),*args,current_mem,reset,new,proofs[0],guard,resetting,proofs[1]])
                else:body=app('recover_stop',[self.code(a[0]),self.code(a[1]),*args,current_mem,proofs[0],guard])
        else:
            body='fun_ext (λ index. grind'+(' only ('+', '.join(self.hypotheses)+')' if self.hypotheses else '')+')' 
        self.declarations += [name+' : '+(self.binders+' → ' if self.binders else '')+''.join(premise+' → ' for premise in self.premises)+statement,
                              name+(' '+self.arguments if self.arguments else '')+(' '+' '.join(self.hypotheses) if self.hypotheses else '')+' = '+body]
        return after,name+(' '+self.arguments if self.arguments else '')+(' '+' '.join(self.hypotheses) if self.hypotheses else '')

    def generate(self):
        state,proof=self.run(self.program,{})
        if self.needed is None:
            return States(self.program,self.inputs,self.vector,label=self.label,needed=self.used).generate()
        helpers=self.label+'_self : (value : ℕ) → eqb value value ≡ true\n'+self.label+'_self value = grind\n'
        helpers+=self.label+'_simplify : {left right : ℕ → ℕ} → ((witness : ℕ) → cond (eqb witness witness) left right ≡ right) → left ≡ right\n'+self.label+'_simplify proof = proof 0\n'
        return helpers+'\n'+'\n\n'.join(self.declarations)+'\n',{'root_proof':proof,'root_memory':self.memory(state),
            'parameters':self.variables,'environment':[natural(v) for v in self.environment],
            'premises':self.premises,'hypotheses':self.hypotheses,
            'used_environmental_indices':sorted(self.used),'decoder_values':{str(i):self.choice_values[i] for i in sorted(self.used)},
            'steps':self.count,'final_cells':{str(i):natural(v) for i,v in sorted(state.items())}}
