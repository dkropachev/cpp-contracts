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
                 builtin_targets=(), builtin_receipts=None, source_evidence=None):
        from .builtin import targets, configure_extension, ASSUMPTION
        self.builtin_targets=targets(builtin_targets)
        if source_evidence is not None:
            from .evidence import LifetimeEvidence
            if type(source_evidence) is not LifetimeEvidence:
                raise ValueError('strategy needs the installed LifetimeEvidence collector')
        if self.builtin_targets and source_evidence is None and (type(builtin_receipts)is not list or builtin_receipts):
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
            self.extension=configure_extension(self.extension,self.builtin_targets,builtin_receipts,evidence=source_evidence)
            if self.adapter:self.adapter=replace(self.adapter,extension=self.extension)
            self.external_assumptions=(*self.external_assumptions,ASSUMPTION)
        self.source_evidence = source_evidence
        if source_evidence is not None:
            from .evidence import configure_evidence
            if source_evidence.builtin_targets != self.builtin_targets:
                raise ValueError('strategy and evidence builtin targets differ')
            self.extension = configure_evidence(self.extension,source_evidence)
            if self.adapter:self.adapter=replace(self.adapter,extension=self.extension)
        self.component_adapter = self.adapter
        if source_evidence is not None and self.component_adapter is None:
            from pathlib import Path
            from .adapters import ComponentAdapter
            from .algebra import Reify
            self.component_adapter = ComponentAdapter(self.extension,Reify,Path(__file__).with_name('Lifetime.antt'))

    def identity(self):
        data={"implementation":implementation_identity(),"expected_outcomes":self.expected_outcomes,"loop_bounds":self.loop_bounds,
            "adapter":self.adapter.implementation_identity() if self.adapter else None,
            "builtin_targets":list(self.builtin_targets),"extractor":self.extension.implementation_identity()}
        if self.component_adapter is not None:
            data['component_adapter'] = self.component_adapter.implementation_identity()
        return {**data,"fingerprint":digest(data)}

    def _require_entry(self,ir,profile_id,function_id,contract,contracts,directory):
        from .algebra import Reify
        from .admissibility import require_source_entry
        # Preserve installed adapter behavior. Base borrowed source certification
        # needs actual caller/world obligations, never numeric metadata alone.
        if self.adapter is not None:return
        profile=next(p for p in ir['profiles']if p['id']==profile_id)
        function=next(f for f in [*profile['functions'],*profile.get('supporting_definitions',[]),
            *profile.get('native_supporting_definitions',[])]if f['id']==function_id)
        if not any(p['type']['kind']=='reference'for p in function['parameters']):return
        try:
            selected=self.component_adapter
            options={}if selected is None else {'validator':selected.validate,
                'implementation':lambda:selected.current_implementation(
                    selected_definitions=tuple(ir.get('selected_definitions',[])),
                    native_lifecycle_owners=tuple(ir.get('native_lifecycle_owners',[])))}
            model=Reify(ir,profile_id,function_id,contracts,**options)
            require_source_entry(model,contract,directory)
        except Unsupported as error:
            raise BackendUnsupported(str(error)) from error

    def generate(self,ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root):
        if self.adapter:
            raise BackendUnsupported("installed component adapter needs its own independent executable traversal")
        self._require_entry(ir,profile_id,function_id,contract,contracts,directory)
        from .rattle import generate
        try:
            files,theorems=generate(ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root,
                outcome_cases=self.expected_outcomes.get(function_id),loop_bounds=self.loop_bounds,
                source_adapter=self.component_adapter)
        except Unsupported as error:
            raise BackendUnsupported(str(error)) from error
        return GeneratedProject(1,self.semantics,
            verification_input_fingerprint(ir,profile_id,function_id,contract,contracts),files,theorems)

    def generate_source_contracts(self,ir,profile_id,function_id,contract,contracts,directory,rattle_root,antt_root):
        self._require_entry(ir,profile_id,function_id,contract,contracts,directory)
        try:
            files,theorems=generate_component(ir,profile_id,function_id,contract,contracts,directory,antt_root,
                outcome_cases=self.expected_outcomes.get(function_id),adapter=self.component_adapter,loop_bounds=self.loop_bounds)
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
