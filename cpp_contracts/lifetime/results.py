"""Source-bound facts for record prvalues, never a constructor-name lookup."""

from cpp_contracts.ir.native import capture_native_ast


def prvalue_fact(lowerer, cursor, *, parameter=False, copy=False):
    """Join the live CIndex occurrence to the shared native frontend capture.

    CIndex hides materialization/elision nodes. A constructor-looking CallExpr
    alone cannot distinguish mandatory prvalue elision from optional NRVO.
    Native identities stay local to this observation; serialized facts use the
    exact source occurrence instead of process-local JSON addresses.
    """
    capture = capture_native_ast(lowerer.clang, lowerer.tu, lowerer.source,
                                 lowerer.source_context)
    extent = lowerer.source.extent(lowerer.clang, cursor)
    locations = {(item['json_id'], item['kind']): item for item in capture['source_locations']}
    allowed = {'CXXTemporaryObjectExpr', 'CXXConstructExpr', 'CallExpr', 'CXXMemberCallExpr', 'InitListExpr', 'CXXFunctionalCastExpr'}
    found = []

    def visit(node, functional=False):
        if not isinstance(node, dict):
            return
        constructor_conversion=(node.get('kind')=='CXXFunctionalCastExpr'
            and node.get('castKind')=='ConstructorConversion' and node.get('valueCategory')=='prvalue')
        if node.get('kind') in allowed and node.get('valueCategory') == 'prvalue' and not(
                node.get('kind')=='CXXConstructExpr' and functional) and (
                node.get('kind')!='CXXFunctionalCastExpr' or constructor_conversion):
            location = locations.get((node.get('id'), node['kind']), {}).get('range', {})
            begin, end = location.get('begin') or {}, location.get('end') or {}
            b, e = begin.get('expansion'), end.get('expansion')
            raw_end = node.get('range', {}).get('end', {})
            raw_end = raw_end.get('expansionLoc', raw_end)
            if (b and e and b['file'] == extent['begin']['file'] and e['file'] == extent['end']['file']
                    and b['offset'] == extent['begin']['offset']
                    and e['offset'] + raw_end.get('tokLen', 0) == extent['end']['offset']):
                if begin.get('spelling') != b or end.get('spelling') != e:
                    lowerer.fail(cursor, 'record prvalue macro spelling needs a separate occurrence rule')
                found.append((node['kind'], bool(node.get('isElidable', False))))
        for child in node.get('inner', []):
            visit(child, functional or constructor_conversion)

    visit(capture['ast'])
    facts = set(found)
    if (len(facts) != 1 or next(iter(facts))[1]
            or (next(iter(facts))[0] == 'CXXConstructExpr' and not(parameter or copy))):
        lowerer.fail(cursor, 'record result needs a unique actual prvalue; optional NRVO is unsupported')
    return {'native_kind': next(iter(facts))[0], 'value_category': 'prvalue',
            'elision': 'parameter-object' if parameter else 'memberwise-copy' if copy else 'mandatory-same-record-prvalue', 'source': extent}


def record_cast_operand(lowerer, cursor, children):
    """Join an evaluated cast operand separately from unevaluated decltype refs."""
    c=lowerer.clang
    capture=capture_native_ast(c,lowerer.tu,lowerer.source,lowerer.source_context)
    extent=lowerer.source.extent(c,cursor)
    locations={(item['json_id'],item['kind']):item for item in capture['source_locations']}
    def span(node):
        value=locations.get((node.get('id'),node.get('kind')),{}).get('range',{})
        begin,end=value.get('begin')or{},value.get('end')or{}
        b,e=begin.get('expansion'),end.get('expansion')
        raw=node.get('range',{}).get('end',{});raw=raw.get('expansionLoc',raw)
        if not b or not e or begin.get('spelling')!=b or end.get('spelling')!=e:return None
        return (b['file'],b['offset'],e['file'],e['offset']+raw.get('tokLen',0))
    def key(value):return(value['begin']['file'],value['begin']['offset'],value['end']['file'],value['end']['offset'])
    found=[]
    def visit(node):
        if not isinstance(node,dict):return
        if node.get('kind')=='CXXStaticCastExpr' and span(node)==key(extent):
            if node.get('castKind')=='NoOp' and node.get('valueCategory')in{'lvalue','xvalue'} and len(node.get('inner',[]))==1:
                found.append(span(node['inner'][0]))
        for child in node.get('inner',[]):visit(child)
    visit(capture['ast'])
    facts=set(found)
    matches=[child for child in children if key(lowerer.source.extent(c,child)) in facts]
    if len(facts)!=1 or None in facts or len(matches)!=1:
        lowerer.fail(cursor,'record cast requires its unique source-bound evaluated operand')
    return matches[0]
