// Adjacent source contract declarations. Implementations remain in the original source.
#pragma once
namespace cpp_contract_sidecars {

//@ target downstream_cpp::wrap_add_u32(unsigned int, unsigned int) noexcept
//@ bind {"canonical_signature": "unsigned int (unsigned int, unsigned int) noexcept", "id": "clang:2f57c7c8eaece02527e00849495ebfdf322ab216d438375f6db16b302390f43b", "owner": {"column": 10, "file": "src/math_ops.cc", "line": 11, "offset": 165}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "3c9c6e133bb3684f982a51c3cf27ff19b6d8cdb121173a92825ac6df4957e8aa", "input_fingerprint": "9151e96f65bf9e74585c712b2c78f531ed1dd80afd77225eac6f1235d3214cba", "source_fingerprint": "b9062306e846554042c988dd81f695ad51033a7d5841dba70f7afd833be02ea1"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires true
//@ ensures result == machine(a + b)
//@ throws false
//@ modifies nothing
unsigned int contract_2f57c7c8eaece02527e0(unsigned int a, unsigned int b) noexcept;

//@ target downstream_cpp::checked_inc_u32(unsigned int) noexcept
//@ bind {"canonical_signature": "unsigned int (unsigned int) noexcept", "id": "clang:5fe6ccab58b3e0deab50938ad5f873b6eca57524cfc999d2a07475c02bfb5781", "owner": {"column": 10, "file": "src/math_ops.cc", "line": 15, "offset": 243}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "3c9c6e133bb3684f982a51c3cf27ff19b6d8cdb121173a92825ac6df4957e8aa", "input_fingerprint": "9151e96f65bf9e74585c712b2c78f531ed1dd80afd77225eac6f1235d3214cba", "source_fingerprint": "b9062306e846554042c988dd81f695ad51033a7d5841dba70f7afd833be02ea1"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires x < 4294967295
//@ ensures result == x + 1
//@ throws false
//@ modifies nothing
unsigned int contract_5fe6ccab58b3e0deab50(unsigned int x) noexcept;

//@ target downstream_cpp::min_u32(unsigned int, unsigned int) noexcept
//@ bind {"canonical_signature": "unsigned int (unsigned int, unsigned int) noexcept", "id": "clang:810bc1ee6d147f6837e144a3b54a92c33aeccf4031b95adb84aa540fcb7cdaad", "owner": {"column": 10, "file": "src/math_ops.cc", "line": 3, "offset": 37}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "3c9c6e133bb3684f982a51c3cf27ff19b6d8cdb121173a92825ac6df4957e8aa", "input_fingerprint": "9151e96f65bf9e74585c712b2c78f531ed1dd80afd77225eac6f1235d3214cba", "source_fingerprint": "b9062306e846554042c988dd81f695ad51033a7d5841dba70f7afd833be02ea1"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires true
//@ ensures result <= a && result <= b && (result == a || result == b)
//@ throws false
//@ modifies nothing
unsigned int contract_810bc1ee6d147f6837e1(unsigned int a, unsigned int b) noexcept;
}
