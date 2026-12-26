"""Comprehensive host-only tests for Issue #17 (ABI, linking, and external runtime boundaries).

Zero skipped tests; runs completely offline without Docker or heavy Bazel builds.
Covers:
  1. Representative call & linked-component composition under Linux x86-64 System V ABI
     and Rattle internal ABI assumptions (positive composition + ABI mismatch rejection).
  2. Explicit checked / conditional / unsupported treatment of unwinding, allocation,
     inline assembly, and system_interfaces boundaries (never omitted, never silently proved).
  3. Fail-closed trust accounting: unproved internal functions and unknown external
     interfaces cannot enter the trusted set; unresolved dependencies propagate explicitly.
  4. Complete manifest recording and deterministic multi-axis invalidation across runtime
     identity, link inputs, ABI configuration, external models, executable ELF, and tampering.
  5. Integration with elf, calls, interfaces, checked_interfaces, application, and providers.
"""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import struct
import tempfile
import unittest

from cpp_contracts.executable.composition import (
    AbiMismatchError,
    AbiProfile,
    AbiType,
    BoundaryClassification,
    CallSignature,
    CompositionError,
    DefinedSymbol,
    ExternalModelSpec,
    F64_TYPE,
    I32_TYPE,
    ImportedSymbol,
    LINUX_X86_64_SYSV_ABI,
    LINUX_X86_64_SYSV_NO_RED_ZONE_ABI,
    LinkedComponent,
    PTR_TYPE,
    RATTLE_X86_64_LINUX_ABI,
    REQUIRED_BOUNDARY_CATEGORIES,
    RuntimeIdentity,
    STRUCT_16_INT_TYPE,
    STRUCT_24_MEM_TYPE,
    SelectedAbi,
    TrustBoundaryError,
    TrustedExternalDeclaration,
    U8_TYPE,
    U32_TYPE,
    U64_TYPE,
    VOID_TYPE,
    abi_profile_from_selected,
    assess_abi_linking_boundaries,
    default_closed_boundaries,
    inspect_elf_boundaries,
    lower_call_signature,
    revalidate_boundary_report,
    validate_sysv_abi,
)
from cpp_contracts.executable.composition.application import application_boundary_manifest
from cpp_contracts.executable.composition.calls import call_chain_abi_contract
from cpp_contracts.executable.composition.checked_interfaces import checked_interface_boundary_summary
from cpp_contracts.executable.composition.interfaces import (
    boundary_summary_from_object_matrix,
    object_boundary_matrix,
)
from cpp_contracts.executable.composition.providers import provider_boundary_summary
from tests.test_composition_interfaces import objects_fixture
from tests.test_composition_selected import load_stimulus


def _make_elf(*, eh_frame=False, exec_stack=False, interpreter=None, needed=False):
    """Minimal synthetic ELF64 x86-64 envelope for static header boundary inspection."""
    phnum = 1 + int(eh_frame) + int(exec_stack) + int(interpreter is not None) + int(needed)
    data = bytearray(1024)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 512, 64, 0, 0, 64, 56, phnum, 0, 0, 0)
    # PT_LOAD executable covering the file
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, 0, 0, 1024, 1024, 4096)
    slot = 64 + 56
    if eh_frame:
        struct.pack_into("<IIQQQQQQ", data, slot, 0x6474E550, 4, 600, 600, 600, 32, 32, 4)
        slot += 56
    if exec_stack:
        struct.pack_into("<IIQQQQQQ", data, slot, 0x6474E551, 7, 0, 0, 0, 0, 0, 16)
        slot += 56
    if interpreter is not None:
        raw = interpreter.encode("utf-8") + b"\0"
        data[700:700 + len(raw)] = raw
        struct.pack_into("<IIQQQQQQ", data, slot, 3, 4, 700, 700, 700, len(raw), len(raw), 1)
        slot += 56
    if needed:
        struct.pack_into("<qQ", data, 800, 1, 42)  # DT_NEEDED
        struct.pack_into("<qQ", data, 816, 0, 0)
        struct.pack_into("<IIQQQQQQ", data, slot, 2, 4, 800, 800, 800, 32, 32, 8)
    return bytes(data)


class AbiContractAndCompositionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

        self.leaf_obj = self.root / "leaf.o"
        self.bridge_obj = self.root / "bridge.o"
        self.main_obj = self.root / "main.o"
        self.runtime_lib = self.root / "libruntime.a"
        self.libc_model = self.root / "libc_sysv.model.antt"
        self.unwind_model = self.root / "no_unwind.model.antt"
        self.asm_model = self.root / "no_asm.model.antt"
        self.elf_path = self.root / "app.elf"

        self.leaf_obj.write_bytes(b"ELF-OBJ-LEAF-V1")
        self.bridge_obj.write_bytes(b"ELF-OBJ-BRIDGE-V1")
        self.main_obj.write_bytes(b"ELF-OBJ-MAIN-V1")
        self.runtime_lib.write_bytes(b"AR-RUNTIME-V1")
        self.libc_model.write_text("-- modeled external syscall and allocator interface\n")
        self.unwind_model.write_text("-- checked -fno-exceptions / no unwinding tables model\n")
        self.asm_model.write_text("-- checked absence of inline assembly model\n")
        self.elf_path.write_bytes(load_stimulus())

        self.abi = LINUX_X86_64_SYSV_ABI
        self.sig_u32_to_u32 = CallSignature((U32_TYPE,), U32_TYPE)
        self.sig_main = CallSignature((), U8_TYPE)
        self.sig_write = CallSignature((I32_TYPE, PTR_TYPE, U64_TYPE), U64_TYPE)

    def _composed_inputs(self, *, abi=None):
        abi = self.abi if abi is None else abi
        sig_u32 = CallSignature((U32_TYPE,), U32_TYPE)
        sig_main = CallSignature((), U8_TYPE)
        sig_write = CallSignature((I32_TYPE, PTR_TYPE, U64_TYPE), U64_TYPE)

        leaf = LinkedComponent(
            name="leaf",
            role="object",
            path=self.leaf_obj,
            abi=abi,
            defined_symbols=(
                DefinedSymbol("leaf::verified", "internal_proved", sig_u32, abi, proof_ref="proof:leaf.verified#v1"),
            ),
            imported_symbols=(),
        )
        bridge = LinkedComponent(
            name="bridge",
            role="object",
            path=self.bridge_obj,
            abi=abi,
            defined_symbols=(
                DefinedSymbol("bridge::forward", "internal_proved", sig_u32, abi, proof_ref="proof:bridge.forward#v1"),
            ),
            imported_symbols=(
                ImportedSymbol("leaf::verified", sig_u32, abi, relocation_kind="R_X86_64_PLT32"),
            ),
        )
        main = LinkedComponent(
            name="main",
            role="object",
            path=self.main_obj,
            abi=abi,
            defined_symbols=(
                DefinedSymbol("main", "internal_proved", sig_main, abi, proof_ref="proof:main#v1"),
            ),
            imported_symbols=(
                ImportedSymbol("bridge::forward", sig_u32, abi, relocation_kind="R_X86_64_PLT32"),
                ImportedSymbol("sys_write", sig_write, abi, relocation_kind="R_X86_64_PLT32"),
            ),
            boundary_uses=("system_interfaces",),
        )
        runtimes = (
            RuntimeIdentity(
                name="cpp-contracts-runtime",
                version="0.1.0",
                kind="static-archive",
                path=self.runtime_lib,
                abi=abi,
            ),
            RuntimeIdentity(
                name="linux-x86_64-kernel-abi",
                version="6.18-pinned",
                kind="kernel-abi",
                declared_digest="a" * 64,
                abi=abi,
            ),
        )
        models = (
            ExternalModelSpec(
                name="linux_syscalls",
                path=self.libc_model,
                declared_interfaces=("sys_write",),
                signatures={"sys_write": sig_write},
                abi=abi,
                justification="Pinned Linux x86-64 write(2) syscall model",
            ),
            ExternalModelSpec(
                name="no_unwinding_check",
                path=self.unwind_model,
                declared_interfaces=(),
                abi=abi,
                justification="Verified -fno-exceptions compilation with zero EH frames",
            ),
            ExternalModelSpec(
                name="no_inline_asm_check",
                path=self.asm_model,
                declared_interfaces=(),
                abi=abi,
                justification="Verified AST/IR contains zero inline assembly statements",
            ),
        )
        trusted_decls = (
            TrustedExternalDeclaration(
                symbol="sys_write",
                external_model="linux_syscalls",
                component="linux-kernel",
                justification="Bounded write(2) syscall modeled in linux_syscalls",
            ),
        )
        boundaries = {
            "unwinding": BoundaryClassification(
                category="unwinding",
                status="checked",
                treatment="verified no-unwinding compilation profile (-fno-exceptions)",
                model_name="no_unwinding_check",
                checked_obligation="obligations.no_eh_tables",
            ),
            "allocation": BoundaryClassification(
                category="allocation",
                status="conditional",
                treatment="bounded by pinned allocator wrapper and memory-refusal model",
                assumptions=("allocator wrappers preserve declared alignment and bounds",),
            ),
            "assembly": BoundaryClassification(
                category="assembly",
                status="checked",
                treatment="verified zero user inline assembly in compiled objects",
                model_name="no_inline_asm_check",
                checked_obligation="obligations.zero_inline_asm",
            ),
            "system_interfaces": BoundaryClassification(
                category="system_interfaces",
                status="conditional",
                treatment="Linux x86-64 syscall model for declared write(2) boundary",
                assumptions=("Linux kernel satisfies pinned syscall ABI semantics",),
            ),
        }
        return dict(
            abi=abi,
            components=(leaf, bridge, main),
            runtime_identities=runtimes,
            boundaries=boundaries,
            external_models=models,
            trusted_external_declarations=trusted_decls,
            executable=self.elf_path,
            require_sysv_abi=True,
        )

    def test_sysv_abi_lowering_registers_stack_spills_and_sret(self):
        self.assertEqual(validate_sysv_abi(LINUX_X86_64_SYSV_ABI)["conforms_to"], "linux-x86_64-sysv-amd64")
        self.assertEqual(validate_sysv_abi(LINUX_X86_64_SYSV_NO_RED_ZONE_ABI)["red_zone_bytes"], 0)

        # 8 integer arguments + 2 FP arguments returning 16-byte struct in rax:rdx
        sig_spill = CallSignature(
            parameters=(U64_TYPE, U64_TYPE, U64_TYPE, U64_TYPE, U64_TYPE, U64_TYPE, U64_TYPE, U32_TYPE, F64_TYPE, F64_TYPE),
            return_type=STRUCT_16_INT_TYPE,
            variadic=True,
        )
        lowered = lower_call_signature(sig_spill, LINUX_X86_64_SYSV_ABI)
        self.assertEqual(lowered["return"], {"passing": "registers", "registers": ["rax", "rdx"]})
        self.assertEqual([p["registers"][0] for p in lowered["parameters"][:6]],
                         ["rdi", "rsi", "rdx", "rcx", "r8", "r9"])
        self.assertEqual(lowered["parameters"][6]["passing"], "stack")
        self.assertEqual(lowered["parameters"][6]["stack_offset_from_entry_rsp"], 8)
        self.assertEqual(lowered["parameters"][7]["passing"], "stack")
        self.assertEqual(lowered["parameters"][7]["stack_offset_from_entry_rsp"], 16)
        self.assertEqual(lowered["parameters"][8]["registers"], ["xmm0"])
        self.assertEqual(lowered["parameters"][9]["registers"], ["xmm1"])
        self.assertEqual(lowered["stack_arg_bytes"], 16)
        self.assertEqual(lowered["call_site_alignment_pad"], 0)
        self.assertEqual(lowered["callee_saved_preserved"], ["rbx", "rbp", "r12", "r13", "r14", "r15"])
        self.assertTrue(lowered["requires_al_sse_count"])
        self.assertEqual(lowered["sse_register_args_used"], 2)

        # Memory return (>16 bytes) consumes hidden sret pointer in rdi, shifting first int param to rsi
        sig_sret = CallSignature((U64_TYPE, U64_TYPE), STRUCT_24_MEM_TYPE)
        lowered_sret = lower_call_signature(sig_sret, LINUX_X86_64_SYSV_ABI)
        self.assertEqual(lowered_sret["return"]["passing"], "hidden_sret")
        self.assertEqual(lowered_sret["return"]["sret_arg_register"], "rdi")
        self.assertEqual(lowered_sret["parameters"][0]["registers"], ["rsi"])
        self.assertEqual(lowered_sret["parameters"][1]["registers"], ["rdx"])

    def test_sysv_abi_validator_rejects_non_conforming_profiles(self):
        bad_profiles = [
            AbiProfile("bad-cc", calling_convention="win64"),
            AbiProfile("bad-int-args", int_arg_registers=("rcx", "rdx", "r8", "r9")),
            AbiProfile("bad-callee-saved", callee_saved_registers=("rbx", "rbp", "r12", "r13", "r14")),
            AbiProfile("bad-stack-align", stack_alignment_bytes=8, entry_stack_mod_alignment=0),
            AbiProfile("bad-red-zone", red_zone_bytes=64),
            RATTLE_X86_64_LINUX_ABI,
        ]
        for profile in bad_profiles:
            with self.subTest(profile=profile.profile_name), self.assertRaises(AbiMismatchError):
                validate_sysv_abi(profile)

        # Also test AbiProfile constructor invariants
        with self.assertRaises(CompositionError):
            AbiProfile("overlap-regs", callee_saved_registers=("rax", "rbx"))
        with self.assertRaises(CompositionError):
            AbiProfile("bool-word", word_bits=True)  # type: ignore[arg-type]
        with self.assertRaises(AbiMismatchError):
            AbiType("too_big_int", "integer", 24, 8)

        self.assertEqual(abi_profile_from_selected(SelectedAbi()), RATTLE_X86_64_LINUX_ABI)
        with self.assertRaises(AbiMismatchError):
            abi_profile_from_selected(SelectedAbi(processor="generic"))

    def test_representative_linked_composition_succeeds_under_stated_abi(self):
        args = self._composed_inputs()
        out_dir = self.root / "composed-out"
        report = assess_abi_linking_boundaries(**args, directory=out_dir)

        self.assertEqual(report["composition_status"], "composed")
        self.assertEqual(report["outcome"], "conditional")
        self.assertFalse(report["unconditional_proved"])
        self.assertEqual(report["blocking_reasons"], [])
        self.assertEqual(len(report["call_edges"]), 3)
        self.assertEqual([e["symbol"] for e in report["call_edges"]],
                         ["leaf::verified", "bridge::forward", "sys_write"])
        self.assertEqual(report["call_edges"][0]["abi_lowering"]["parameters"][0]["registers"], ["rdi"])
        self.assertEqual(report["call_edges"][0]["abi_lowering"]["return"]["registers"], ["rax"])

        manifest = report["manifest"]
        self.assertEqual([i["name"] for i in manifest["link_inputs"]], ["leaf", "bridge", "main"])
        self.assertEqual([r["name"] for r in manifest["runtime_identities"]],
                         ["cpp-contracts-runtime", "linux-x86_64-kernel-abi"])
        self.assertEqual(manifest["unresolved_dependencies"], [])
        self.assertEqual(manifest["unproved_internal_functions"], [])
        self.assertEqual([t["symbol"] for t in manifest["trusted_external_components"]], ["sys_write"])
        self.assertEqual(manifest["trusted_external_components"][0]["model_sha256"],
                         hashlib.sha256(self.libc_model.read_bytes()).hexdigest())
        self.assertEqual(set(report["boundaries"]), set(REQUIRED_BOUNDARY_CATEGORIES))
        self.assertEqual(report["boundaries"]["unwinding"]["status"], "checked")
        self.assertEqual(report["boundaries"]["assembly"]["status"], "checked")
        self.assertEqual(report["boundaries"]["allocation"]["status"], "conditional")
        self.assertEqual(report["boundaries"]["system_interfaces"]["status"], "conditional")

        # Saved JSON round-trip revalidates cleanly
        reloaded = json.loads((out_dir / "report.json").read_text())
        reval = revalidate_boundary_report(reloaded, **args)
        self.assertTrue(reval["current"])
        self.assertEqual(reval["invalidated_axes"], [])
        self.assertEqual(reval["outcome"], "conditional")
        self.assertFalse(reval["unconditional_proved"])

    def test_abi_and_signature_mismatches_are_rejected_fail_closed(self):
        # 1. Caller expects different ABI (no-red-zone) than target SysV ABI
        args = self._composed_inputs()
        leaf, bridge, main = args["components"]
        bad_bridge = LinkedComponent(
            name="bridge",
            role="object",
            path=self.bridge_obj,
            abi=self.abi,
            defined_symbols=bridge.defined_symbols,
            imported_symbols=(
                ImportedSymbol("leaf::verified", self.sig_u32_to_u32, LINUX_X86_64_SYSV_NO_RED_ZONE_ABI),
            ),
        )
        with self.assertRaises(AbiMismatchError):
            assess_abi_linking_boundaries(**dict(args, components=(leaf, bad_bridge, main)))

        # 2. Caller signature disagrees with callee definition (u64 vs u32 parameter)
        sig_wrong = CallSignature((U64_TYPE,), U32_TYPE)
        bad_sig_bridge = LinkedComponent(
            name="bridge",
            role="object",
            path=self.bridge_obj,
            abi=self.abi,
            defined_symbols=bridge.defined_symbols,
            imported_symbols=(ImportedSymbol("leaf::verified", sig_wrong, self.abi),),
        )
        with self.assertRaises(AbiMismatchError):
            assess_abi_linking_boundaries(**dict(args, components=(leaf, bad_sig_bridge, main)))

        # 3. Component compiled with different ABI than composition target
        bad_comp = LinkedComponent(
            name="leaf",
            role="object",
            path=self.leaf_obj,
            abi=RATTLE_X86_64_LINUX_ABI,
            defined_symbols=(
                DefinedSymbol("leaf::verified", "internal_proved", self.sig_u32_to_u32,
                              RATTLE_X86_64_LINUX_ABI, proof_ref="proof:leaf"),
            ),
        )
        with self.assertRaises(AbiMismatchError):
            assess_abi_linking_boundaries(**dict(args, components=(bad_comp, bridge, main)))

        # 4. Duplicate symbol definition across components
        dup_bridge = LinkedComponent(
            name="bridge",
            role="object",
            path=self.bridge_obj,
            abi=self.abi,
            defined_symbols=bridge.defined_symbols + leaf.defined_symbols,
            imported_symbols=bridge.imported_symbols,
        )
        with self.assertRaisesRegex(CompositionError, "duplicate symbol definition"):
            assess_abi_linking_boundaries(**dict(args, components=(leaf, dup_bridge, main)))

        # 5. Unsupported relocation kind
        with self.assertRaises(AbiMismatchError):
            ImportedSymbol("leaf::verified", self.sig_u32_to_u32, self.abi, relocation_kind="R_ARM_CALL")

    def test_boundary_categories_checked_conditional_unsupported_and_never_proved(self):
        args = self._composed_inputs()

        # Unsupported unwinding or inline assembly forces overall unsupported status
        for category, reason in (
            ("unwinding", "C++ throw/catch unwinding tables have no checked proof adapter"),
            ("allocation", "custom global operator new is unmodeled"),
            ("assembly", "inline asm volatile block is unmodeled"),
            ("system_interfaces", "unmodeled ioctl/mmap syscall boundary"),
        ):
            with self.subTest(unsupported_category=category):
                b = dict(args["boundaries"])
                b[category] = BoundaryClassification(
                    category=category,
                    status="unsupported",
                    treatment=f"{category} boundary encountered",
                    reason=reason,
                )
                report = assess_abi_linking_boundaries(**dict(args, boundaries=b))
                self.assertEqual(report["outcome"], "unsupported")
                self.assertEqual(report["composition_status"], "unsupported")
                self.assertFalse(report["unconditional_proved"])
                self.assertEqual(report["boundaries"][category]["status"], "unsupported")
                self.assertEqual(report["boundaries"][category]["reason"], reason)

        # Boundary status cannot be "proved"
        with self.assertRaises(TrustBoundaryError):
            BoundaryClassification(category="unwinding", status="proved", treatment="illegal")

        # Checked boundary without model_name or checked_obligation is refused
        with self.assertRaises(TrustBoundaryError):
            BoundaryClassification(category="assembly", status="checked", treatment="missing binding")

        # Checked boundary pointing to an unregistered external model is refused
        bad_bounds = dict(args["boundaries"])
        bad_bounds["assembly"] = BoundaryClassification(
            category="assembly",
            status="checked",
            treatment="claims checked against missing model",
            model_name="nonexistent_model",
            checked_obligation="obligations.asm",
        )
        with self.assertRaises(TrustBoundaryError):
            assess_abi_linking_boundaries(**dict(args, boundaries=bad_bounds))

        # Omitting any of the 4 required boundary categories is refused
        for missing in REQUIRED_BOUNDARY_CATEGORIES:
            partial = {k: v for k, v in args["boundaries"].items() if k != missing}
            with self.subTest(missing=missing), self.assertRaises(TrustBoundaryError):
                assess_abi_linking_boundaries(**dict(args, boundaries=partial))

        # Default closed boundaries mark unwinding & assembly unsupported, allocation & system_interfaces conditional
        defaults = default_closed_boundaries()
        self.assertEqual(defaults["unwinding"].status, "unsupported")
        self.assertEqual(defaults["assembly"].status, "unsupported")
        self.assertEqual(defaults["allocation"].status, "conditional")
        self.assertEqual(defaults["system_interfaces"].status, "conditional")

    def test_elf_boundary_signals_eh_frame_exec_stack_and_dynamic_loader(self):
        eh_elf = _make_elf(eh_frame=True)
        obs_eh = inspect_elf_boundaries(eh_elf)
        self.assertTrue(obs_eh["has_eh_frame"])
        self.assertFalse(obs_eh["executable_stack"])
        self.assertFalse(obs_eh["has_dynamic_dependencies"])

        dyn_elf = _make_elf(interpreter="/lib64/ld-linux-x86-64.so.2", needed=True)
        obs_dyn = inspect_elf_boundaries(dyn_elf)
        self.assertTrue(obs_dyn["has_dynamic_dependencies"])
        self.assertEqual(obs_dyn["interpreters"], ["/lib64/ld-linux-x86-64.so.2"])

        exec_stack_elf = _make_elf(exec_stack=True)
        obs_stack = inspect_elf_boundaries(exec_stack_elf)
        self.assertTrue(obs_stack["executable_stack"])

        # Supplying dynamic ELF or executable-stack ELF to closed composition forces unsupported
        args = self._composed_inputs()
        for label, payload in (("dynamic", dyn_elf), ("exec_stack", exec_stack_elf)):
            elf_file = self.root / f"{label}.elf"
            elf_file.write_bytes(payload)
            report = assess_abi_linking_boundaries(**dict(args, executable=elf_file))
            self.assertEqual(report["outcome"], "unsupported")
            self.assertEqual(report["composition_status"], "unsupported")

        # EH frame presence is surfaced in unwinding boundary record
        eh_file = self.root / "with_eh.elf"
        eh_file.write_bytes(eh_elf)
        report_eh = assess_abi_linking_boundaries(**dict(args, executable=eh_file))
        self.assertTrue(report_eh["boundaries"]["unwinding"]["elf_eh_frame_present"])

    def test_trust_accounting_forbids_unproved_internal_or_unknown_external_trust(self):
        args = self._composed_inputs()
        leaf, bridge, main = args["components"]

        # 1. Unproved internal function stays in unproved_internal_functions, NEVER trusted, blocks composition
        unproved_leaf = LinkedComponent(
            name="leaf",
            role="object",
            path=self.leaf_obj,
            abi=self.abi,
            defined_symbols=(
                DefinedSymbol("leaf::verified", "internal_unproved", self.sig_u32_to_u32, self.abi),
            ),
        )
        report = assess_abi_linking_boundaries(**dict(args, components=(unproved_leaf, bridge, main)))
        self.assertEqual(report["outcome"], "unproved")
        self.assertEqual(report["composition_status"], "incomplete")
        self.assertFalse(report["unconditional_proved"])
        self.assertEqual([f["symbol"] for f in report["manifest"]["unproved_internal_functions"]], ["leaf::verified"])
        self.assertNotIn("leaf::verified", [t["symbol"] for t in report["manifest"]["trusted_external_components"]])

        # 2. Reclassifying an unproved internal function as a trusted external axiom MUST FAIL CLOSED
        fake_model_file = self.root / "fake_internal.model"
        fake_model_file.write_text("-- attempt to reclassify internal function\n")
        bad_models = args["external_models"] + (
            ExternalModelSpec("cheat_model", fake_model_file, declared_interfaces=("leaf::verified",), abi=self.abi),
        )
        bad_trusted = args["trusted_external_declarations"] + (
            TrustedExternalDeclaration("leaf::verified", "cheat_model", "fake-ext", "attempt to bypass proof"),
        )
        with self.assertRaises(TrustBoundaryError):
            assess_abi_linking_boundaries(
                **dict(args, components=(unproved_leaf, bridge, main),
                       external_models=bad_models, trusted_external_declarations=bad_trusted)
            )

        # 3. Internal object disguising its own symbol as external_modeled MUST FAIL CLOSED
        disguised_leaf = LinkedComponent(
            name="leaf",
            role="object",
            path=self.leaf_obj,
            abi=self.abi,
            defined_symbols=(
                DefinedSymbol("sys_write", "external_modeled", self.sig_write, self.abi, external_model="linux_syscalls"),
            ),
        )
        with self.assertRaises(TrustBoundaryError):
            assess_abi_linking_boundaries(**dict(args, components=(disguised_leaf,)))

        # 4. Unknown external interface attempting to enter trusted_external_declarations MUST FAIL CLOSED
        unknown_trusted = args["trusted_external_declarations"] + (
            TrustedExternalDeclaration("mystery_c_fn", "linux_syscalls", "libmystery", "not declared in model"),
        )
        with self.assertRaises(TrustBoundaryError):
            assess_abi_linking_boundaries(**dict(args, trusted_external_declarations=unknown_trusted))

        missing_model_trusted = args["trusted_external_declarations"] + (
            TrustedExternalDeclaration("mystery_c_fn", "unregistered_model", "libmystery", "missing model"),
        )
        with self.assertRaises(TrustBoundaryError):
            assess_abi_linking_boundaries(**dict(args, trusted_external_declarations=missing_model_trusted))

        # 5. Unknown external symbol imported by a component remains in unresolved_dependencies (never trusted)
        sig_mystery = CallSignature((U64_TYPE,), VOID_TYPE)
        main_with_unknown = LinkedComponent(
            name="main",
            role="object",
            path=self.main_obj,
            abi=self.abi,
            defined_symbols=main.defined_symbols,
            imported_symbols=main.imported_symbols + (ImportedSymbol("unknown_ext_fn", sig_mystery, self.abi),),
        )
        unresolved_report = assess_abi_linking_boundaries(
            **dict(args, components=(leaf, bridge, main_with_unknown))
        )
        self.assertEqual(unresolved_report["outcome"], "unproved")
        self.assertEqual(unresolved_report["composition_status"], "incomplete")
        self.assertFalse(unresolved_report["unconditional_proved"])
        self.assertEqual([u["symbol"] for u in unresolved_report["manifest"]["unresolved_dependencies"]],
                         ["unknown_ext_fn"])
        self.assertNotIn("unknown_ext_fn",
                         [t["symbol"] for t in unresolved_report["manifest"]["trusted_external_components"]])

        # 6. Even if a symbol appears in ExternalModelSpec.declared_interfaces WITHOUT explicit trust declaration,
        # it stays unresolved rather than silently becoming trusted.
        no_trust_report = assess_abi_linking_boundaries(
            **dict(args, trusted_external_declarations=())
        )
        self.assertEqual(no_trust_report["outcome"], "unproved")
        self.assertEqual([u["symbol"] for u in no_trust_report["manifest"]["unresolved_dependencies"]], ["sys_write"])
        self.assertEqual(no_trust_report["manifest"]["trusted_external_components"], [])

        # 7. Conflicting signatures for an unresolved external symbol across two components fails closed
        bridge_conflict = LinkedComponent(
            name="bridge",
            role="object",
            path=self.bridge_obj,
            abi=self.abi,
            defined_symbols=bridge.defined_symbols,
            imported_symbols=bridge.imported_symbols + (
                ImportedSymbol("unknown_ext_fn", CallSignature((U32_TYPE,), U32_TYPE), self.abi),
            ),
        )
        with self.assertRaises(AbiMismatchError):
            assess_abi_linking_boundaries(**dict(args, components=(leaf, bridge_conflict, main_with_unknown)))

        # 8. foreign-object cannot declare internal_proved symbols, and marks composition unsupported
        foreign_obj = self.root / "foreign.o"
        foreign_obj.write_bytes(b"FOREIGN-OBJECT")
        foreign_proved = LinkedComponent(
            name="foreign_lib",
            role="foreign-object",
            path=foreign_obj,
            abi=self.abi,
            defined_symbols=(
                DefinedSymbol("foreign::fn", "internal_proved", self.sig_u32_to_u32, self.abi, proof_ref="fake"),
            ),
        )
        with self.assertRaises(TrustBoundaryError):
            assess_abi_linking_boundaries(**dict(args, components=(foreign_proved,)))

        foreign_unproved = LinkedComponent(
            name="foreign_lib",
            role="foreign-object",
            path=foreign_obj,
            abi=self.abi,
        )
        foreign_report = assess_abi_linking_boundaries(**dict(args, components=(leaf, bridge, main, foreign_unproved)))
        self.assertEqual(foreign_report["outcome"], "unsupported")
        self.assertEqual(foreign_report["composition_status"], "unsupported")

        # 9. Runtime archive defining an explicitly modeled external symbol composes cleanly
        rt_comp = LinkedComponent(
            name="linux-kernel",
            role="runtime",
            path=self.runtime_lib,
            abi=self.abi,
            defined_symbols=(
                DefinedSymbol("sys_write", "external_modeled", self.sig_write, self.abi, external_model="linux_syscalls"),
            ),
        )
        rt_report = assess_abi_linking_boundaries(
            **dict(args, components=(leaf, bridge, main, rt_comp), trusted_external_declarations=())
        )
        self.assertEqual(rt_report["composition_status"], "composed")
        self.assertEqual(rt_report["outcome"], "conditional")
        self.assertEqual([t["symbol"] for t in rt_report["manifest"]["trusted_external_components"]], ["sys_write"])

        # 10. Runtime symlink target swap invalidates even when target bytes are identical
        rt_copy = self.root / "libruntime_copy.a"
        rt_copy.write_bytes(self.runtime_lib.read_bytes())
        rt_link = self.root / "libruntime_link.a"
        rt_link.symlink_to(self.runtime_lib)
        sym_args = dict(
            args,
            runtime_identities=(
                RuntimeIdentity("cpp-contracts-runtime", "0.1.0", "static-archive", path=rt_link, abi=self.abi),
            ),
        )
        sym_report = assess_abi_linking_boundaries(**sym_args)
        self.assertTrue(revalidate_boundary_report(sym_report, **sym_args)["current"])
        rt_link.unlink()
        rt_link.symlink_to(rt_copy)
        sym_reval = revalidate_boundary_report(sym_report, **sym_args)
        self.assertFalse(sym_reval["current"])
        self.assertIn("runtime_identity", sym_reval["invalidated_axes"])

    def test_multi_axis_invalidation_runtime_link_abi_model_elf_and_tampering(self):
        args = self._composed_inputs()
        report = assess_abi_linking_boundaries(**args)
        self.assertTrue(revalidate_boundary_report(report, **args)["current"])

        # Axis 1: Runtime identity bytes change
        orig_rt = self.runtime_lib.read_bytes()
        try:
            self.runtime_lib.write_bytes(orig_rt + b"-PATCHED")
            res = revalidate_boundary_report(report, **args)
            self.assertFalse(res["current"])
            self.assertIn("runtime_identity", res["invalidated_axes"])
        finally:
            self.runtime_lib.write_bytes(orig_rt)
        self.assertTrue(revalidate_boundary_report(report, **args)["current"])

        # Axis 1b: Kernel ABI runtime version/digest change
        altered_runtimes = (
            args["runtime_identities"][0],
            RuntimeIdentity("linux-x86_64-kernel-abi", "6.19-changed", "kernel-abi",
                            declared_digest="b" * 64, abi=self.abi),
        )
        res_kernel = revalidate_boundary_report(report, **dict(args, runtime_identities=altered_runtimes))
        self.assertFalse(res_kernel["current"])
        self.assertIn("runtime_identity", res_kernel["invalidated_axes"])

        # Axis 2a: Link input object bytes change
        orig_leaf = self.leaf_obj.read_bytes()
        try:
            self.leaf_obj.write_bytes(orig_leaf + b"-MUTATED")
            res = revalidate_boundary_report(report, **args)
            self.assertFalse(res["current"])
            self.assertIn("link_inputs", res["invalidated_axes"])
        finally:
            self.leaf_obj.write_bytes(orig_leaf)

        # Axis 2b: Link input ordering change
        reordered = (args["components"][1], args["components"][0], args["components"][2])
        res_order = revalidate_boundary_report(report, **dict(args, components=reordered))
        self.assertFalse(res_order["current"])
        self.assertIn("link_inputs", res_order["invalidated_axes"])

        # Axis 3: ABI configuration change (red_zone_bytes 128 -> 0)
        args_no_rz = self._composed_inputs(abi=LINUX_X86_64_SYSV_NO_RED_ZONE_ABI)
        res_abi = revalidate_boundary_report(report, **args_no_rz)
        self.assertFalse(res_abi["current"])
        self.assertIn("abi_configuration", res_abi["invalidated_axes"])

        # Axis 4: External model bytes change
        orig_model = self.libc_model.read_text()
        try:
            self.libc_model.write_text(orig_model + "-- mutated axiom\n")
            res_model = revalidate_boundary_report(report, **args)
            self.assertFalse(res_model["current"])
            self.assertIn("external_models", res_model["invalidated_axes"])
            self.assertIn("trust_accounting", res_model["invalidated_axes"])
        finally:
            self.libc_model.write_text(orig_model)

        # Axis 4b: Checked boundary model bytes change
        orig_unwind = self.unwind_model.read_text()
        try:
            self.unwind_model.write_text(orig_unwind + "-- changed unwinding model\n")
            res_unwind = revalidate_boundary_report(report, **args)
            self.assertFalse(res_unwind["current"])
            self.assertIn("external_models", res_unwind["invalidated_axes"])
            self.assertIn("boundaries", res_unwind["invalidated_axes"])
        finally:
            self.unwind_model.write_text(orig_unwind)

        # Axis 5: Executable ELF bytes change
        orig_elf = self.elf_path.read_bytes()
        try:
            self.elf_path.write_bytes(orig_elf + b"\x00")
            res_elf = revalidate_boundary_report(report, **args)
            self.assertFalse(res_elf["current"])
            self.assertIn("executable", res_elf["invalidated_axes"])
        finally:
            self.elf_path.write_bytes(orig_elf)

        # Axis 6: Report tampering (forged outcome="proved", unconditional_proved=True, dropped boundary)
        for mutate in (
            lambda r: r.update(outcome="proved"),
            lambda r: r.update(unconditional_proved=True),
            lambda r: r["manifest"].update(trusted_external_components=[]),
            lambda r: r["boundaries"].pop("unwinding"),
            lambda r: r.update(manifest_fingerprint="0" * 64),
        ):
            tampered = deepcopy(report)
            mutate(tampered)
            res_tamper = revalidate_boundary_report(tampered, **args)
            self.assertFalse(res_tamper["current"])
            self.assertNotEqual(res_tamper["outcome"], "proved")
            self.assertFalse(res_tamper["unconditional_proved"])

        # Axis 7: Deleted link input fails cleanly with current=False
        self.leaf_obj.unlink()
        try:
            res_missing = revalidate_boundary_report(report, **args)
            self.assertFalse(res_missing["current"])
            self.assertIn("inputs_unavailable", res_missing["invalidated_axes"])
            self.assertEqual(res_missing["outcome"], "unproved")
        finally:
            self.leaf_obj.write_bytes(orig_leaf)

    def test_cross_module_boundary_integrations(self):
        # 1. calls.call_chain_abi_contract
        contract = call_chain_abi_contract(RATTLE_X86_64_LINUX_ABI)
        self.assertEqual(contract["outcome"], "unproved")
        self.assertEqual(contract["call_chain"], ["main", "bridge::forward", "leaf::verified"])
        self.assertEqual(contract["lowerings"]["bridge::forward"]["parameters"][0]["registers"], ["rdi"])
        self.assertEqual(contract["lowerings"]["main"]["return"]["registers"], ["rax"])
        with self.assertRaises(AbiMismatchError):
            call_chain_abi_contract(AbiProfile("x86-32", target="i386-linux", word_bits=32, pointer_size_bytes=4))

        # 2. interfaces.boundary_summary_from_object_matrix
        matrix = object_boundary_matrix(objects_fixture(), known_internal_ids=[1, 2, 3, 4])
        obj_summary = boundary_summary_from_object_matrix(matrix, selected_abi=SelectedAbi())
        self.assertEqual(obj_summary["outcome"], "unproved")
        self.assertFalse(obj_summary["unconditional_proved"])
        self.assertEqual(obj_summary["trusted_external_components"], [])
        self.assertEqual(len(obj_summary["unproved_internal_functions"]), 1)
        self.assertEqual(len(obj_summary["unresolved_dependencies"]), 8)
        self.assertEqual(set(obj_summary["boundaries"]), set(REQUIRED_BOUNDARY_CATEGORIES))

        # 3. checked_interfaces.checked_interface_boundary_summary
        synthetic_checked = {
            "schema_version": 1,
            "kind": "selected-checked-native-interfaces",
            "outcome": "unproved",
            "checked_bridge_roots": ["r1"],
            "boundary_matrix": matrix,
            "inputs": {
                "ordered_object_files": [{"path": "/a/calls.rto", "sha256": "1" * 64}],
                "runtime_inputs": [{"path": "/a/rt.rto", "sha256": "2" * 64}],
                "selected": {"external_models": {"m": {"path": "/a/m.antt", "sha256": "3" * 64}}},
            },
        }
        chk_summary = checked_interface_boundary_summary(synthetic_checked)
        self.assertEqual(chk_summary["outcome"], "unproved")
        self.assertFalse(chk_summary["unconditional_proved"])
        self.assertEqual(chk_summary["trusted_external_components"], [])
        self.assertEqual(len(chk_summary["link_inputs"]), 1)
        self.assertEqual(len(chk_summary["runtime_identities"]), 1)
        self.assertEqual(set(chk_summary["boundaries"]), set(REQUIRED_BOUNDARY_CATEGORIES))
        with self.assertRaises(CompositionError):
            checked_interface_boundary_summary({**synthetic_checked, "outcome": "proved"})

        # 4. application.application_boundary_manifest
        synthetic_app = {
            "kind": "application-inputs",
            "outcome": "unproved",
            "reviewed_plans": ["a" * 64, "b" * 64, "c" * 64],
            "ordered_inputs": ["/cache/core", "/cache/std", "/cache/calls"],
        }
        app_manifest = application_boundary_manifest(
            synthetic_app,
            runtime_identities=[{"name": "rattle-runtime", "sha256": "9" * 64}],
        )
        self.assertEqual(app_manifest["outcome"], "unproved")
        self.assertFalse(app_manifest["unconditional_proved"])
        self.assertEqual(len(app_manifest["manifest_fingerprint"]), 64)
        self.assertTrue(app_manifest["unresolved_dependencies"])
        self.assertEqual(set(app_manifest["boundaries"]), set(REQUIRED_BOUNDARY_CATEGORIES))

        # 5. providers.provider_boundary_summary
        synthetic_provider = {
            "schema_version": 1,
            "kind": "conditional-function-providers",
            "outcome": "unproved",
            "reviewed_plan": "d" * 64,
            "selected": {"main": {}, "bridge": {}, "leaf": {}},
            "pending": ["actual Program membership", "matching Choices tables", "linked object origin and runtime"],
        }
        prov_summary = provider_boundary_summary(synthetic_provider)
        self.assertEqual(prov_summary["outcome"], "unproved")
        self.assertFalse(prov_summary["unconditional_proved"])
        self.assertEqual(prov_summary["selected_roles"], ["bridge", "leaf", "main"])
        self.assertEqual(prov_summary["unresolved_dependencies"], synthetic_provider["pending"])
        self.assertEqual(prov_summary["trusted_external_components"], [])
        self.assertEqual(set(prov_summary["boundaries"]), set(REQUIRED_BOUNDARY_CATEGORIES))


if __name__ == "__main__":
    unittest.main()
