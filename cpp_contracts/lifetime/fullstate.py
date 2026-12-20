"""Checked full-store proof factoring from the independent target.

Every generated equality is an obligation against unchanged V and its model.
Source parameters stay universal; environmental values and the output-cell
index have no added bounds. Tactic failure never supplies correspondence.
"""
import itertools
from .algebra import Unsupported
from .target import summarize

PROOF_IMPORTS = 'from Prim.Native.Nat use ◌-◌\nfrom cpp_contracts_checked.Lifetime use bit as model_bit\n'


def boolean(term):
    return term[0] in {'bool','not','==','!=','<','<=','>','>=','&&','||'} or (
        term[0]=='input' and term[2]=='bool')


def natural(term):
    op=term[0]
    if op=='num':return str(term[1])
    if op=='bool':return str(term[1]).lower()
    if op=='input':
        return '(not (eqb '+term[1]+' 0))' if term[2]=='bool' else term[1]
    if op=='cast':return natural(term[2])
    if op=='if':return '(cond '+' '.join(natural(t) for t in term[1:])+')'
    if op=='not':return '(not '+natural(term[1])+')'
    if op in {'&&','||'}:return '('+natural(term[1])+' '+op+' '+natural(term[2])+')'
    if op in {'==','!=','<','<=','>','>='}:
        left,right=term[1:]
        if op in {'>','>='}:left,right=right,left
        comparison='beq' if boolean(left) else {'==':'eqb','!=':'eqb','<':'ltb','>':'ltb','<=':'leb','>=':'leb'}[op]
        value='('+comparison+' '+natural(left)+' '+natural(right)+')'
        return '(not '+value+')' if op=='!=' else value
    if op in {'wrapping_add','wrapping_sub','wrapping_mul'}:
        left,right=map(natural,term[1:]);modulus=str(2**64)
        value={'wrapping_add':left+' + '+right,'wrapping_sub':left+' + '+modulus+' - '+right,
               'wrapping_mul':left+' * '+right}[op]
        return '(('+value+') % '+modulus+')'
    if op=='&':
        mask=term[2]
        if mask[0]!='num' or (mask[1]+1)&mask[1]:
            raise Unsupported('target proof factoring needs a low unsigned mask')
        return '('+natural(term[1])+' % '+str(mask[1]+1)+')'
    raise Unsupported('target proof factoring has an unresolved expression: '+op)


def successor(count,tail='zero'):
    for _ in range(count):tail='(suc '+tail+')'
    return tail


def generate(text,inputs,cells):
    if type(cells)is not int or not 4<=cells<2**64:
        raise Unsupported('finite source store must fit the unsigned64 selector domain')
    choices=[i for i,item in enumerate(inputs) if item['kind']!='source-parameter']
    term=summarize(text,{'p'+str(i) for i in choices})
    params=['p'+str(i) for i in range(len(inputs))]
    source_indices=[i for i,item in enumerate(inputs) if item['kind']=='source-parameter']
    ranges=[f'p{i} < {2**inputs[i]["type"]["bits"]}' for i in source_indices]
    hypotheses=['h'+str(i) for i in source_indices]
    proof='\n'
    proof+='pub bit_range : (value : Bool) → model_bit value < 2\nbit_range false = grind\nbit_range true = grind\n'
    proof+='pub summary_equal_self : (value : ℕ) → eqb value value ≡ true\nsummary_equal_self value = grind\n'
    proof+='pub summary_simplify : {left right : ℕ} → ((witness : ℕ) → true ≡ true → cond (eqb witness witness) left right ≡ right) → left ≡ right\nsummary_simplify proof = proof 0 refl\n'
    proof+='abbrev pub executable_summary : '+'ℕ → '*(len(inputs)+1)+'ℕ\n'
    proof+='executable_summary '+' '.join(params+['cell_index'])+' = '+natural(term)+'\n'
    far=successor(cells,'rest')
    proof+=f'pub summary_far : (rest address : ℕ) → ltb address {cells} ≡ true → eqb {far} address ≡ false\nsummary_far rest address small = grind only (small)\n'
    proof+=f'pub summary_outside : (index : ℕ) → ltb index {cells} ≡ false → (address : ℕ) → ltb address {cells} ≡ true → eqb index address ≡ false\nsummary_outside index outside address small = grind only (outside, small)\n'
    proof+='pub summary_nonzero : (failure : ℕ) → eqb (suc failure) 0 ≡ false\nsummary_nonzero failure = grind\n'
    binders=' '.join('('+p+' : ℕ)' for p in params+['cell_index'])
    call=' '.join(params+['cell_index'])
    # Each checked cell lemma has its own elaboration task. The universal
    # source_form statement and every original cell/domain remain unchanged.
    for address in range(cells+1):
        index=successor(address) if address<cells else far
        extra=['rest'] if address==cells else []
        helper='source_cell_'+str(address)
        helper_binders=' '.join('('+p+' : ℕ)' for p in params+extra)
        helper_call=' '.join(params+[index])
        proof+='pub '+helper+' : '+(helper_binders+' → ' if helper_binders else '')+' → '.join(ranges+['source '+helper_call+' ≡ executable_summary '+helper_call])+'\n'
        for values in itertools.product([False,True],repeat=len(choices)):
            patterns=list(params);lemmas=[]
            for choice,nonzero in zip(choices,values):
                patterns[choice]='(suc failure'+str(choice)+')' if nonzero else 'zero'
                if nonzero:lemmas.append('summary_nonzero failure'+str(choice))
            selected=['summary_equal_self']+lemmas
            if address==cells:selected+=['summary_far rest']
            tactic='summary_simplify (λ witness trivial. simp ('+', '.join(selected)+') (grind only ('+', '.join(hypotheses or ['trivial'])+')))'
            proof+=helper+' '+' '.join(patterns+extra+hypotheses)+' = '+tactic+'\n'
    proof+='pub source_form : '+binders+' → '+' → '.join(ranges+['source '+call+' ≡ executable_summary '+call])+'\n'
    for address in range(cells+1):
        index=successor(address) if address<cells else far
        extra=['rest'] if address==cells else []
        proof+='source_form '+' '.join(params+[index]+hypotheses)+' = source_cell_'+str(address)+' '+' '.join(params+extra+hypotheses)+'\n'
    proof+='pub source_zero_tail : '+binders+' → '+' → '.join(ranges+[f'ltb cell_index {cells} ≡ false','source '+call+' ≡ 0'])+'\n'
    proof+='source_zero_tail '+' '.join(params+['cell_index']+hypotheses+['outside'])+' = rw (source_form '+' '.join(params+['cell_index']+hypotheses)+') (summary_simplify (λ witness trivial. simp (summary_equal_self, summary_outside cell_index outside) (grind only (outside))))\n'
    arguments=[];bounds=[]
    for i,item in enumerate(inputs):
        if item['kind']=='source-parameter' and item['type']['kind']=='bool':
            arguments.append('(bit known.args.p'+str(i)+')')
            bounds.append('(bit_range known.args.p'+str(i)+')')
        else:
            arguments.append('known.args.p'+str(i))
            if item['kind']=='source-parameter':bounds.append('known.ranges.p'+str(i))
    invocation='source_form '+' '.join(arguments+['known.args.cell_index']+bounds)
    mirror='''pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Rattle.checked.crate.needs use verified-returns-goal
from Rattle.checked.specs use source_form, bit_range, bit
pub verified-returns {𝓁} : verified-returns-goal {𝓁}
verified-returns known = rw ('''+invocation+''') (grind_qf only known)
'''
    return proof,mirror
