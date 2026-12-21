"""Dynamic handled scalar exceptions for the installed coroutine dialect.

The payload is saved independently of result/control cells: ordinary source calls
can overwrite cells1/3 while a handled exception remains active.
"""
from dataclasses import dataclass
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime.algebra import cell,code,lit,seq,write


@dataclass(frozen=True)
class HandledBody:
    """Private compiler context around an unchanged actual source handler body."""
    body: dict


def needs_context(functions,root):
    pending=[root];seen=set()
    while pending:
        identity=pending.pop()
        if identity in seen:continue
        seen.add(identity);function=functions.get(identity)
        if not function or not function.get('body'):continue
        for node in walk_nodes(function['body']):
            if node['op']=='coro-rethrow':return True
            if node['op']=='call':pending.append(node['target'])
    return False


class HandledException:
    def __init__(self,reifier,node):
        self.reifier=reifier
        self.active,self.value,self.type=(reifier.temporary(node)for _ in range(3))

    def initialize(self):
        return seq(*(write(address,lit(0))for address in (self.active,self.value,self.type)))

    def rethrow(self):
        return code('branch',cell(self.active),code('finish',2,cell(self.value),cell(self.type)),
                    code('finish',3,lit(0),lit(0)))

    def handler(self,node):
        saved=[self.reifier.temporary(node)for _ in range(3)]
        addresses=(self.active,self.value,self.type)
        save=seq(*(write(destination,cell(address))for destination,address in zip(saved,addresses)))
        activate=seq(write(self.active,lit(1)),write(self.value,cell(1)),write(self.type,cell(3)))
        body=self.reifier.statement(node)
        restore=seq(*(write(address,cell(previous))for address,previous in zip(addresses,saved)))
        return seq(save,activate,code('cleanup',body,restore))
