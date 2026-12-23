"""Explicit development adapter for the conservative source-frame model.

No default C++ entry is admitted by importing this module. This adapter has its
own dialect and a declared allocation overapproximation. Exact source refinement,
independent runtime/MIR emission and progress remain separate requirements.
"""
from pathlib import Path

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from cpp_contracts.lifetime import schema
from cpp_contracts.lifetime.adapters import ComponentAdapter,BASE_OPERATIONS
from .capture import coroutine_body
from .evidence import FrameEvidence
from .factory import DevelopmentFactory
from .frame_code import FRAME_OPERATIONS
from .frame_nodes import build_frame_node
from .frame_source import lower_factory_initialization
from .language import FrameLowerer,FrameReify,SEMANTICS,implementation_identity,validate
from .native_endpoints import capture_endpoints
from .source_regions import lower_source_regions

DEVELOPMENT_SEMANTICS=SEMANTICS+'.allocation-overapprox-development'
POLICY='conservative-storage-overapproximation-v1'


class DevelopmentReify(FrameReify):
    def statement(self,node):
        if isinstance(node,dict)and node.get('op')=='coro-frame':
            if self.context.get('configuration',{}).get('allocation_policy')!=POLICY:
                raise IRError('source-frame development model requires its explicitly bound policy')
            return DevelopmentFactory(self,node,allocation_policy=POLICY).compile()
        return super().statement(node)


def development_adapter(*,evidence,coroutines):
    """Explicit installed scope; unavailable bodies still propagate unsupported."""
    if type(evidence)is not FrameEvidence or type(coroutines)is not tuple or not coroutines or any(
            not isinstance(value,str)or not value.startswith('clang:')for value in coroutines
    )or len(set(coroutines))!=len(coroutines):
        raise IRError('development frame adapter needs exact canonical targets and complete evidence sink')
    selected=tuple(sorted(coroutines))
    class DevelopmentLowerer(FrameLowerer):
        frame_evidence=evidence
        def lower(self,cursor):
            self.begin_function(cursor)
            if coroutine_body(self.clang,cursor)is None:return super().lower(cursor)
            identity=canonical_identity(self.clang,cursor,self.source)[0]
            if identity not in selected:
                self.fail(cursor,'coroutine lies outside the explicit development adapter scope')
            native=self.compiler().native
            endpoints=capture_endpoints(self.clang,self.tu,self.source,native)
            factory=lower_factory_initialization(self,cursor,native,endpoints)
            regions=lower_source_regions(self,cursor,native,endpoints,factory)
            return factory['parameters'],factory['result_type'],build_frame_node(self,cursor,factory,regions,
                native=native,endpoints=endpoints)
    class Extension:
        Lowerer=DevelopmentLowerer
        semantics=DEVELOPMENT_SEMANTICS
        schema_version=1
        @staticmethod
        def implementation_identity():
            value={'language':implementation_identity(),'evidence':evidence.identity(),
                   'coroutines':list(selected),'allocation_policy':POLICY,'scope':'development-safety-model'}
            return{**value,'fingerprint':digest(value)}
        @staticmethod
        def validate(report):return validate(report,semantics=DEVELOPMENT_SEMANTICS)
    Extension.evidence=evidence
    return ComponentAdapter(extension=Extension,Reifier=DevelopmentReify,
        algebra_source=Path(__file__).with_name('FrameLifetime.antt'),operations=BASE_OPERATIONS+FRAME_OPERATIONS,
        configuration={'frame_language_version':1,'allocation_policy':POLICY,'coroutines':list(selected)},
        algebra_dependencies={'ScalarLifetime.antt':Path(schema.__file__).with_name('Lifetime.antt')})
