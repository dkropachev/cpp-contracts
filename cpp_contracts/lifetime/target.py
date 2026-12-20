"""Symbolically simplify the independent emitter's closed scalar target language.

This is a compiler pass over our own target, never a C++ parser or a serialized
semantic-Code interpreter. Its full-store result remains a checked obligation
against the unchanged source encoding. No target simplification is trusted as a
proof of correspondence.
"""
import re
from .algebra import Unsupported

class Parser:
    def __init__(self,text):
        self.t=re.findall(r'\d+u64|\d+|[A-Za-z_][A-Za-z_0-9]*|&&|\|\||==|!=|<=|>=|[^\s]',text);self.i=0
    def peek(self):return self.t[self.i] if self.i<len(self.t) else None
    def pop(self,want=None):
        t=self.peek();self.i+=1
        if want is not None and t!=want:raise ValueError((self.i,want,t,self.t[max(0,self.i-6):self.i+6]))
        return t
    def expr(self,limit=0):
        t=self.pop()
        if t=='!':left=('not',self.expr(90))
        elif t=='(':
            left=self.expr()
            if self.peek()==',':
                items=[left]
                while self.peek()==',':self.pop();items.append(self.expr())
                left=('tuple',*items)
            self.pop(')')
        elif t=='if':
            cond=self.expr();self.pop('{');yes=self.expr();self.pop('}');self.pop('else')
            if self.peek()=='if':no=self.expr()
            else:self.pop('{');no=self.expr();self.pop('}')
            left=('if',cond,yes,no)
        elif t in ('true','false'):left=('bool',t=='true')
        elif t and t[0].isdigit():left=('num',int(t.removesuffix('u64')))
        elif t and re.fullmatch('[A-Za-z_][A-Za-z_0-9]*',t):left=('var',t)
        else:raise ValueError(('expression',t,self.i))
        precedence={'||':10,'&&':20,'==':30,'!=':30,'<':40,'>':40,'<=':40,'>=':40,'&':50}
        while True:
            t=self.peek()
            if t=='.' and 100>=limit:
                self.pop();field=self.pop()
                if field.isdigit():left=('get',left,int(field))
                elif field in ('wrapping_add','wrapping_sub','wrapping_mul'):
                    self.pop('(');value=self.expr();self.pop(')');left=(field,left,value)
                else:raise ValueError(('postfix',field))
            elif t=='as' and 80>=limit:self.pop();left=('cast',self.pop(),left)
            elif t in precedence and precedence[t]>=limit:
                self.pop();left=(t,left,self.expr(precedence[t]+1))
            else:return left
    def conditional(self):
        self.pop('if');cond=self.expr();yes=self.block();no=[]
        if self.peek()=='else':
            self.pop();no=[self.conditional()] if self.peek()=='if' else self.block()
        return ('if',cond,yes,no)
    def block(self):
        self.pop('{');out=[]
        while self.peek()!='}':
            t=self.peek()
            if t=='let':
                self.pop()
                if self.peek()=='mut':self.pop()
                name=self.pop();self.pop('=');value=self.expr();self.pop(';');out.append(('let',name,value))
            elif t=='if':out.append(self.conditional())
            elif self.i+1<len(self.t) and self.t[self.i+1]=='=':
                name=self.pop();self.pop('=');value=self.expr();self.pop(';');out.append(('set',name,value))
            else:
                value=self.expr()
                if self.peek()==';':raise ValueError('unexpected discarded expression')
                out.append(('result',value))
                if self.peek()!='}':raise ValueError(('tail',self.peek()))
        self.pop('}');return out

N=lambda n:('num',n)
B=lambda b:('bool',b)
def simplify(op,*args):
    if op=='if':
        c,a,b=args
        if c[0]=='bool':return a if c[1]else b
        if a==b:return a
    if op=='get'and args[0][0]=='tuple':return args[0][args[1]+1]
    if op=='cast':
        kind,a=args
        if kind!='u64':raise ValueError(('cast',kind))
        if a[0]=='num' or (a[0]=='input'and a[2]=='u64'):return a
        return ('cast',kind,a)
    if op=='not':
        if args[0][0]=='bool':return B(not args[0][1])
        if args[0][0]=='not':return args[0][1]
    if op in ('==','!=')and args[0]==args[1]:return B(op=='==')
    if op in ('&&','||'):
        a,b=args
        if a[0]=='bool':return b if a[1]==(op=='&&')else a
        if b[0]=='bool':return a if b[1]==(op=='&&')else b
    if len(args)==2 and all(isinstance(a,tuple)and a[0]in('num','bool')for a in args):
        a,b=(x[1]for x in args)
        if op in ('==','!=','<','<=','>','>='):return B({'==':a==b,'!=':a!=b,'<':a<b,'<=':a<=b,'>':a>b,'>=':a>=b}[op])
        if op=='&':return N(a&b)
        if op=='wrapping_add':return N((a+b)%2**64)
        if op=='wrapping_sub':return N((a-b)%2**64)
        if op=='wrapping_mul':return N((a*b)%2**64)
    return (op,*args)

def evaluate(e,state,facts):
    op=e[0]
    if op=='var':return state[e[1]]
    if op in('num','bool','input'):return e
    args=[evaluate(a,state,facts) if isinstance(a,tuple)else a for a in e[1:]]
    result=simplify(op,*args)
    if result in facts:return B(facts[result])
    if result[0]=='!=':
        equal=('==',result[1],result[2])
        if equal in facts:return B(not facts[equal])
    return result

def execute(block,state,facts):
    state=state.copy()
    for statement in block:
        op=statement[0]
        if op in ('let','set'):state[statement[1]]=evaluate(statement[2],state,facts)
        elif op=='result':state['$result']=evaluate(statement[1],state,facts)
        elif op=='if':
            cond=evaluate(statement[1],state,facts)
            if cond[0]=='bool':
                chosen=execute(statement[2]if cond[1]else statement[3],state,facts)
                state.update({k:v for k,v in chosen.items()if k in state or k=='$result'})
            else:
                yes=execute(statement[2],state,{**facts,cond:True});no=execute(statement[3],state,{**facts,cond:False})
                for k in state:state[k]=simplify('if',cond,yes[k],no[k])
        else:raise ValueError(op)
    return state

def render(e):
    op=e[0]
    if op=='num':return str(e[1])+'u64'
    if op=='bool':return str(e[1]).lower()
    if op in {'input','var'}:return e[1]
    if op=='cast':return '('+render(e[2])+' as '+e[1]+')'
    if op=='if':return '(if '+render(e[1])+' {'+render(e[2])+'} else {'+render(e[3])+'})'
    if op in('==','!=','<','<=','>','>=','&','&&','||'):return '('+render(e[1])+' '+op+' '+render(e[2])+')'
    if op=='not':return '!('+render(e[1])+')'
    if op.startswith('wrapping_'):return '('+render(e[1])+').'+op+'('+render(e[2])+')'
    if op=='tuple':return '('+','.join(render(v)for v in e[1:])+')'
    if op=='get':return '('+render(e[1])+').'+str(e[2])
    raise ValueError(('render',op))

def parse_program(text, environmental_names):
    start=text.index('\n{\nlet mut m0');end=text.index('\n}\n\n#[total]\nfn main()')+2
    prefix=text[:start];suffix=text[end:];body=text[start:end].strip()
    parameters=re.search(r'pub fn verified\((.*?)\)',prefix)[1]
    names={};choices=[]
    for item in parameters.split(', '):
        name,kind=item.split(': ');names[name]=('input',name,kind)
        if name in environmental_names:
            if kind!='u64':raise Unsupported('environmental target slot must be u64')
            choices.append(name)
    if set(choices)!=set(environmental_names):raise Unsupported('environmental target slots differ')
    if len(choices)>8:raise Unsupported('full-store proof factoring is limited to eight environmental slots')
    parser=Parser(body);statements=parser.block()
    if parser.peek()is not None:raise ValueError('trailing target tokens')
    return prefix,suffix,statements,names,choices


def summarize(text, environmental_names):
    _,_,statements,names,choices=parse_program(text,environmental_names)
    def branch(index,facts):
        if index==len(choices):return execute(statements,names,facts)['$result']
        name=choices[index];cond=('==',names[name],N(0))
        return simplify('if',cond,branch(index+1,{**facts,cond:True}),branch(index+1,{**facts,cond:False}))
    return branch(0,{})


def simplified_program(text,environmental_names,cells):
    """Constant propagation and guard elimination over the independent target.

    The result still executes scalar store assignments and selects a final cell.
    It never calls a specification or obtains any value from the serialized V.
    """
    prefix,suffix,statements,names,choices=parse_program(text,environmental_names)
    def branch(index,facts):
        if index==len(choices):
            state=execute(statements,names,facts)
            return '\n'.join('m'+str(i)+' = '+render(state['m'+str(i)])+';'for i in range(cells)if state['m'+str(i)]!=N(0))
        name=choices[index];cond=('==',names[name],N(0))
        return 'if '+render(cond)+' {\n'+branch(index+1,{**facts,cond:True})+'\n} else {\n'+branch(index+1,{**facts,cond:False})+'\n}'
    projection=next(s[1]for s in reversed(statements)if s[0]=='result')
    declarations='\n'.join('let mut m'+str(i)+' = 0u64;'for i in range(cells))
    return prefix+'\n{\n'+declarations+'\n'+branch(0,{})+'\n'+render(projection)+'\n}'+suffix
