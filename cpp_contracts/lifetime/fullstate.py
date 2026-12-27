"""Checked full-store proof factoring from the independent target.

Every generated equality is an obligation against unchanged V and its model.
Source parameters stay universal; environmental values and the output-cell
index have no added bounds. Tactic failure never supplies correspondence.
"""
import itertools
from .algebra import Unsupported
from .target import simplified_program

PROOF_IMPORTS = 'from Prim.Native.Nat use ◌-◌\nfrom cpp_contracts_checked.Lifetime use bit as model_bit\n'


def low_mask_width(mask):
    if (not isinstance(mask, tuple) or len(mask) != 2 or mask[0] != 'num'
            or type(mask[1]) is not int or not 0 <= mask[1] < 2**64
            or (mask[1] + 1) & mask[1]):
        raise Unsupported('target proof factoring needs a low unsigned64 mask')
    return (mask[1] + 1).bit_length() - 1


def low_mask_operand(term):
    """Admit the arithmetic mask-operand subset implemented by this bridge.

    Boolean conversion and conditional operands need separate typed rules;
    accepting their rendered text would defer missing rules to elaboration.
    """
    op = term[0]
    if op == 'num':
        if type(term[1]) is not int or not 0 <= term[1] < 2**64:
            raise Unsupported('low-mask operand needs an unsigned64 literal')
    elif op == 'input':
        if term[2] not in {'u32', 'u64'}:
            raise Unsupported('low-mask operand needs an unsigned integer input')
    elif op == 'cast' and term[1] == 'u64':
        low_mask_operand(term[2])
    elif op in {'wrapping_add', 'wrapping_sub', 'wrapping_mul'}:
        low_mask_operand(term[1])
        low_mask_operand(term[2])
    elif op == '&':
        low_mask_operand(term[1])
        low_mask_width(term[2])
    else:
        raise Unsupported('low-mask operand lacks an arithmetic proof rule: ' + op)


def low_mask_facts(term, bindings):
    """Exact mask equations at operands of the independent target summary.

    Bindings name the emitter's public inputs, never compiler context fields
    for intermediate results. Every equation still needs real elaboration and
    kernel checking; finding a mask supplies no correspondence verdict.
    """
    facts = set()

    def substitute(node):
        if not isinstance(node, tuple):
            return node
        if node[0] == 'input':
            if node[1] not in bindings:
                raise Unsupported('mask operand has no actual target input binding')
            return ('input', bindings[node[1]], node[2])
        return tuple(substitute(part) for part in node)

    def visit(node):
        if not isinstance(node, tuple):
            return
        if node[0] == '&':
            width = low_mask_width(node[2])
            low_mask_operand(node[1])
            facts.add((width, natural(substitute(node[1]))))
        for child in node[1:]:
            visit(child)
    visit(term)
    return tuple(sorted(facts))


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
        low_mask_width(mask)
        return '('+natural(term[1])+' % '+str(mask[1]+1)+')'
    raise Unsupported('target proof factoring has an unresolved expression: '+op)


def successor(count,tail='zero'):
    for _ in range(count):tail='(suc '+tail+')'
    return tail


RETURN_BRIDGE_RULES = """unfoldable pub restricted {𝓁} : {A : Type 𝓁} {B : A → Type 0} → (goal : Type 𝓁) → goal ≡ ((known : A) → B known) → (A → Type 0) → Type 𝓁
restricted {A} {B} _ _ condition = (known : A) → condition known → B known
pub coverage {𝓁} : (limit index : ℕ) → (P : Type 𝓁) → ((cell : ℕ) → cell < limit → index ≡ cell → P) → (limit ≤ index → P) → P
coverage zero index P at tail = tail grind
coverage (suc limit) zero P at tail = at 0 grind refl
coverage (suc limit) (suc index) P at tail = coverage limit index P (λ cell small same. at (suc cell) (grind only (small)) (ap suc same)) (λ large. tail (grind only (large)))
"""


def return_bridge(form, tail, cells, *, mask_facts=(), tail_theorem="source_zero_tail"):
    """Factor the same actual MIR goal over every cell and its unbounded tail.

    Definitional equality exposes the compiler's existing context type; no
    compiler-generated record identifier is guessed. Every helper retains that
    context. Checked exhaustive coverage removes the local selector premises.
    """
    signature='pub verified-returns {𝓁} : verified-returns-goal {𝓁}'
    proof="""pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Rattle.checked.crate.needs use verified-returns-goal
from Rattle.checked.specs use source_form, bit_range, bit
from Prim.Native.Nat use ℕ, zero, suc, ◌<◌, ◌≤◌
from std.Path use ◌≡◌, refl, ap
from Rattle.checked.specs use source_zero_tail
"""
    proof=proof.replace("from Rattle.checked.specs use source_zero_tail", "from Rattle.checked.specs use "+tail_theorem)
    if mask_facts:
        proof+='from Prim.Native.Nat use bit_and, ◌%◌, ◌+◌\n'
        arithmetic = [f'◌{operator}◌' for operator in ('-', '*')
                      if any(f' {operator} ' in operand for _, operand in mask_facts)]
        if arithmetic:
            proof+='from Prim.Native.Nat use '+', '.join(arithmetic)+'\n'
        proof+='from native.Bits use bit_and-two-pow-sub-one\n'
    proof+=RETURN_BRIDGE_RULES
    for width in sorted({width for width,_ in mask_facts}):
        proof+=f'pub low_mask_{width} : (value : ℕ) → bit_and value {2**width-1} ≡ value % {2**width}\n'
        proof+=f'low_mask_{width} value = bit_and-two-pow-sub-one {width} value\n'
    equations=''.join(f', low_mask_{width} ({operand})' for width,operand in mask_facts)
    for cell in range(cells):
        proof+=f'pub selector_{cell} {{𝓁}} : restricted (verified-returns-goal {{𝓁}}) refl (λ known. known.args.cell_index ≡ {cell})\nunfolding restricted\n'
        proof+=f'selector_{cell} known selector_is = rw ({form}) (rw selector_is (grind_qf only (known, selector_is{equations})))\n'
    proof+=f'pub selector_tail {{𝓁}} : restricted (verified-returns-goal {{𝓁}}) refl (λ known. {cells} ≤ known.args.cell_index)\nunfolding restricted\n'
    proof+=f'selector_tail known outside = rw ({tail}) (grind_qf only (known, outside{equations}))\n'
    proof+=f'pub in_bounds {{𝓁}} : (index : ℕ) → index < {cells} → restricted (verified-returns-goal {{𝓁}}) refl (λ known. known.args.cell_index ≡ index)\nunfolding restricted\n'
    for cell in range(cells):
        proof+=f'in_bounds {successor(cell)} small known selector_is = selector_{cell} known selector_is\n'
    proof+=f'in_bounds {successor(cells,"rest")} small known selector_is = grind only (small)\n'
    proof+=signature+'\nunfolding restricted\n'
    proof+=f'verified-returns known = coverage {cells} known.args.cell_index _ (λ index small same. in_bounds index small known same) (λ outside. selector_tail known outside)\n'
    return proof


def generate(text,inputs,cells):
    """Generate the executable, full-store specification and MIR return proof together."""
    if type(cells)is not int or not 4<=cells<2**64:
        raise Unsupported('finite source store must fit the unsigned64 selector domain')
    from .entry import machine_input
    choices=[i for i,item in enumerate(inputs) if not machine_input(item)]
    params=['p'+str(i) for i in range(len(inputs))]
    executable, term = simplified_program(text, {params[i] for i in choices}, cells)
    source_indices=[i for i,item in enumerate(inputs) if machine_input(item)]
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
    frame_inputs=[i for i,item in enumerate(inputs)if item['kind']=='frame-value']
    if len(frame_inputs)>1:raise Unsupported('multiple independent frame values need an alias relation')
    tail_theorem='source_frame_tail'if frame_inputs else 'source_zero_tail'
    tail_value='p'+str(frame_inputs[0])if frame_inputs else '0'
    proof+='pub '+tail_theorem+' : '+binders+' → '+' → '.join(ranges+[f'ltb cell_index {cells} ≡ false','source '+call+' ≡ '+tail_value])+'\n'
    proof+=tail_theorem+' '+' '.join(params+['cell_index']+hypotheses+['outside'])+' = rw (source_form '+' '.join(params+['cell_index']+hypotheses)+') (summary_simplify (λ witness trivial. simp (summary_equal_self, summary_outside cell_index outside) (grind only (outside))))\n'
    arguments=[];bounds=[]
    for i,item in enumerate(inputs):
        if machine_input(item) and item['type']['kind']=='bool':
            arguments.append('(bit known.args.p'+str(i)+')')
            bounds.append('(bit_range known.args.p'+str(i)+')')
        else:
            arguments.append('known.args.p'+str(i))
            if machine_input(item):bounds.append('known.ranges.p'+str(i))
    invocation='source_form '+' '.join(arguments+['known.args.cell_index']+bounds)
    tail=tail_theorem+' '+' '.join(arguments+['known.args.cell_index']+bounds+['(grind only (outside))'])
    facts=low_mask_facts(term,dict(zip(params,arguments)))
    mirror=return_bridge(invocation,tail,cells,mask_facts=facts,tail_theorem=tail_theorem)
    return executable,proof,mirror
