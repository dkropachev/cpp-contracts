"""Lifetime source components; full independent Rattle correspondence is pending."""
import copy
from dataclasses import replace
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import GeneratedProject, verification_input_fingerprint
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported
from . import extension
from .schema import SEMANTICS, SCHEMA_VERSION, implementation_identity
from .components import generate_component
from .algebra import Unsupported
from .adapters import installed_adapter


class LifetimeStrategy:
    protocol_version = 1
    semantics = SEMANTICS
    schema_version = SCHEMA_VERSION
    extension = extension()
    external_assumptions = ("standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1")

    def __init__(self, *, expected_outcomes=None, adapter=None, loop_bounds=None,
                 builtin_targets=(), builtin_receipts=None):
        from .builtin import targets, configure_extension, ASSUMPTION
        self.builtin_targets=targets(builtin_targets)
        if self.builtin_targets and (type(builtin_receipts)is not list or builtin_receipts):
            raise ValueError('builtin strategy requires an explicit initially empty receipt list')
        self.expected_outcomes=copy.deepcopy(expected_outcomes or {})
        self.loop_bounds=copy.deepcopy({} if loop_bounds is None else loop_bounds)
        if not isinstance(self.loop_bounds,dict) or any(not isinstance(key,str) or type(value)is not int
                or not 0<=value<=8 for key,value in self.loop_bounds.items()):
            raise ValueError('loop bounds must map canonical loop IDs to integers from zero through eight')
        self.adapter=installed_adapter(adapter) if adapter is not None else None
        if self.adapter:
            self.semantics=self.adapter.semantics
            self.schema_version=self.adapter.schema_version
            self.extension=self.adapter.extension
        if self.builtin_targets:
            self.extension=configure_extension(self.extension,self.builtin_targets,builtin_receipts)
            if self.adapter:self.adapter=replace(self.adapter,extension=self.extension)
            self.external_assumptions=(*self.external_assumptions,ASSUMPTION)

    def identity(self):
        data={"implementation":implementation_identity(),"expected_outcomes":self.expected_outcomes,"loop_bounds":self.loop_bounds,
            "adapter":self.adapter.implementation_identity() if self.adapter else None,
            "builtin_targets":list(self.builtin_targets),"extractor":self.extension.implementation_identity()}
        return {**data,"fingerprint":digest(data)}

    def generate(self,ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root):
        if self.adapter:
            raise BackendUnsupported("installed component adapter needs its own independent executable traversal")
        from .rattle import generate
        try:
            files,theorems=generate(ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root,
                outcome_cases=self.expected_outcomes.get(function_id),loop_bounds=self.loop_bounds)
        except Unsupported as error:
            raise BackendUnsupported(str(error)) from error
        return GeneratedProject(1,self.semantics,
            verification_input_fingerprint(ir,profile_id,function_id,contract,contracts),files,theorems)

    def generate_source_contracts(self,ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root):
        try:
            files,theorems=generate_component(ir,profile_id,function_id,contract,contracts,directory,antt_root,
                outcome_cases=self.expected_outcomes.get(function_id),adapter=self.adapter,loop_bounds=self.loop_bounds)
        except Unsupported as error:
            raise BackendUnsupported(str(error)) from error
        return GeneratedProject(1,self.semantics,
            verification_input_fingerprint(ir,profile_id,function_id,contract,contracts),files,theorems)

    def generate_counterexample(self,ir,profile_id,function_id,contract,contracts,project,arguments,antt_root):
        if self.adapter:
            raise BackendUnsupported("component adapter needs an explicit counterexample observation rule")
        from .counterevidence import generate
        try:
            return generate(ir,profile_id,function_id,contract,contracts,project,arguments,antt_root)
        except Unsupported as error:
            raise BackendUnsupported(str(error)) from error
