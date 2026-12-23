"""Associate retained source temporaries with their actual reifier cleanup.

Registration observes source reification order, not runtime completion. The
shared guarded cleanup Code is retained unchanged, including parameter policy.
"""
from dataclasses import dataclass,field
import copy

from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime.algebra import Unsupported


TEMPORARY_OPERATIONS=frozenset({'record-argument','materialize-record'})


@dataclass(frozen=True)
class SourceTemporary:
    node: dict
    binding: object
    destruction: tuple
    created_address: int
    position: int
    call_context: dict


@dataclass
class TemporaryCapture:
    collection: list
    records: list=field(default_factory=list)

    def register(self,node,binding,collection,*,before,registered_before,call_context):
        if (collection is not self.collection or not isinstance(node,dict)
                or node.get('op')not in TEMPORARY_OPERATIONS
                or len(collection)!=before+(len(self.records)-registered_before)+1):
            raise Unsupported('source temporary lost its exact cleanup registration boundary')
        variable=node['variable'];receiver=node['cleanup'].get('receiver',{})
        if (not isinstance(node.get('id'),str) or not node['id']
                or binding.type!=variable['type']
                or receiver.get('op')!='record-reference'
                or receiver.get('variable')!=variable['id']
                or receiver.get('type')!=variable['type']
                or any(item.node['id']==node['id'] or item.node['variable']['id']==variable['id']
                       or item.binding.address==binding.address for item in self.records)):
            raise Unsupported('source temporary has missing, duplicate or ambiguous object identity')
        self.records.append(SourceTemporary(copy.deepcopy(node),binding,collection[-1],binding.address,
            len(collection)-1,copy.deepcopy(call_context)))

    def matched(self,nodes,collection):
        expected={}
        for value in nodes:
            for node in walk_nodes(value):
                if node['op']in TEMPORARY_OPERATIONS:
                    if node['id']in expected:
                        raise Unsupported('source temporary descriptor identity is duplicated')
                    expected[node['id']]=node
        if (collection is not self.collection or len(self.records)!=len(collection)
                or len(expected)!=len(self.records)
                or {item.position for item in self.records}!=set(range(len(collection)))):
            raise Unsupported('source temporaries lack an exact cleanup/descriptor bijection')
        for item in self.records:
            if (expected.get(item.node['id'])!=item.node
                    or item.binding.address!=item.created_address
                    or item.binding.type!=item.node['variable']['type']
                    or collection[item.position]!=item.destruction):
                raise Unsupported('source temporary cleanup is rebound to a different object')
        return tuple(self.records)
