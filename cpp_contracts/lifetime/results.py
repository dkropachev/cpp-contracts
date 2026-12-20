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
    allowed = {'CXXTemporaryObjectExpr', 'CXXConstructExpr', 'CallExpr', 'CXXMemberCallExpr', 'InitListExpr'}
    found = []

    def visit(node):
        if not isinstance(node, dict):
            return
        if node.get('kind') in allowed and node.get('valueCategory') == 'prvalue':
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
            visit(child)

    visit(capture['ast'])
    facts = set(found)
    if (len(facts) != 1 or next(iter(facts))[1]
            or (next(iter(facts))[0] == 'CXXConstructExpr' and not(parameter or copy))):
        lowerer.fail(cursor, 'record result needs a unique actual prvalue; optional NRVO is unsupported')
    return {'native_kind': next(iter(facts))[0], 'value_category': 'prvalue',
            'elision': 'parameter-object' if parameter else 'memberwise-copy' if copy else 'mandatory-same-record-prvalue', 'source': extent}
