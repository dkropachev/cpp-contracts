"""Lifetime source components; full independent Rattle correspondence is pending."""
import copy
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import GeneratedProject, verification_input_fingerprint
from cpp_contracts.verification.generate import Unsupported as BackendUnsupported
from . import extension
from .schema import SEMANTICS, SCHEMA_VERSION, implementation_identity
from .components import generate_component
from .algebra import Unsupported


class LifetimeStrategy:
    protocol_version = 1
    semantics = SEMANTICS
    schema_version = SCHEMA_VERSION
    extension = extension()
    external_assumptions = ("standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1")

    def __init__(self, *, expected_outcomes=None):
        self.expected_outcomes=copy.deepcopy(expected_outcomes or {})

    def identity(self):
        data={"implementation":implementation_identity(),"expected_outcomes":self.expected_outcomes}
        return {**data,"fingerprint":digest(data)}

    @staticmethod
    def generate(*arguments, **options):
        raise BackendUnsupported("independent lifetime IR-to-Rattle state correspondence is not implemented")

    def generate_source_contracts(self,ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root):
        try:
            files,theorems=generate_component(ir,profile_id,function_id,contract,contracts,directory,antt_root,
                outcome_cases=self.expected_outcomes.get(function_id))
        except Unsupported as error:
            raise BackendUnsupported(str(error)) from error
        return GeneratedProject(1,SEMANTICS,
            verification_input_fingerprint(ir,profile_id,function_id,contract,contracts),files,theorems)
