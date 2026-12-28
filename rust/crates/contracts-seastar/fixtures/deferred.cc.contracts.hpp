// Adjacent source contract declarations. Implementations remain in the original source.
#pragma once
namespace cpp_contract_sidecars {
// symbolic C++ type: core_suite::CountAction
struct type_b4603915560e3b14;
// symbolic C++ type: CountAction &&
struct type_b496875937064e05;
// symbolic C++ type: unsigned int *
struct type_feeeb511e27c86e9;

//@ type {"cpp": "core_suite::CountAction", "id": "4e4d0a6bd9559ff45f9472fe7679e49d7aa821a1eea616fe87e556ab425f7dbd", "location": {"column": 8, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 5, "offset": 144}}
struct record_4e4d0a6bd9559ff45f94;

//@ target core_suite::cleanup_cancel()
//@ bind {"canonical_signature": "unsigned int ()", "id": "clang:054c1b38e09dae9740d3b39b90cc8b1b4d8b9908456a30254e96d6f7ae5ded13", "owner": {"column": 10, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 19, "offset": 566}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires true
//@ ensures result == 0
//@ throws false
//@ modifies nothing
unsigned int contract_054c1b38e09dae9740d3();

//@ target core_suite::cleanup_exception()
//@ bind {"canonical_signature": "unsigned int ()", "id": "clang:6aa8ee12c2c06921ec0726ca54e11224e81bb5895ab7c80e44e00ba080c6798e", "owner": {"column": 10, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 37, "offset": 999}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws false
//@ modifies nothing
unsigned int contract_6aa8ee12c2c06921ec07();

//@ target core_suite::cleanup_move()
//@ bind {"canonical_signature": "unsigned int ()", "id": "clang:a1a06cf51285d635b223e3870d260aae033ff6b90a1f050ec50f46cf5c98c810", "owner": {"column": 10, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 28, "offset": 749}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws false
//@ modifies nothing
unsigned int contract_a1a06cf51285d635b223();

//@ target core_suite::cleanup_normal()
//@ bind {"canonical_signature": "unsigned int ()", "id": "clang:b2383e509da2b448291dafa443c8dbf118bf56d0a13e97db837f454555a45bd3", "owner": {"column": 10, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 13, "offset": 419}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 0, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws false
//@ modifies nothing
unsigned int contract_b2383e509da2b448291d();

//@ target core_suite::CountAction::CountAction(unsigned int *) noexcept
//@ bind {"canonical_signature": "void (unsigned int *) noexcept", "id": "clang:d2c4b094569f615bd2207bae655f80660216d6dc09eb9f936212900885fe84ce", "owner": {"column": 14, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 7, "offset": 192}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status pending
void contract_d2c4b094569f615bd220(type_b4603915560e3b14& self, type_feeeb511e27c86e9 value) noexcept;

//@ target core_suite::CountAction::CountAction(core_suite::CountAction &&) noexcept
//@ bind {"canonical_signature": "void (core_suite::CountAction &&) noexcept", "id": "clang:de26dde203bbf8f8eb3175fc40ee98bf428a2b65e5237550c3864bb2f86a6408", "owner": {"column": 5, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 8, "offset": 252}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status pending
void contract_de26dde203bbf8f8eb31(type_b4603915560e3b14& self, type_b496875937064e05 other) noexcept;

//@ target core_suite::CountAction::~CountAction() noexcept
//@ bind {"canonical_signature": "void () noexcept", "id": "clang:f6c7f078b8703d4ca6913d44bdc7c4e777609d740e012911c5c4c2a578254c55", "owner": {"column": 5, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 9, "offset": 322}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status pending
void contract_f6c7f078b8703d4ca691(type_b4603915560e3b14& self) noexcept;

//@ target core_suite::CountAction::operator()() noexcept
//@ bind {"canonical_signature": "void () noexcept", "id": "clang:fbf4c8034bc4cd6ef82edf7331f9d181e98b32efc8c6765b873c8e4d14be078b", "owner": {"column": 10, "file": "contracts/core-suite/fixtures/deferred.cc", "line": 10, "offset": 358}, "ownership": "definition", "profiles": {"c++23-dev": {"dependency_fingerprint": "02136df443a8c15bc568dff42c358059d5e6c7f9155ac6d2ebc849186308e80e", "input_fingerprint": "745b32850401d01d92a3eb036263481447f97dfcf6616a95ae73611bf482c58d", "source_fingerprint": "f15811fc7819bbea58cc0506a4cf62ad90a189564f77b62d981ae8876841dfb9"}}, "qualifiers": {"const": false, "exception_specification": 4, "ref": "none", "static": false}, "template_context": [], "template_parameters": [], "toolchain": "ff22db85363095ffcce53fe3e16075d8769967e5bac4e9bc268ce9b9c1d3430b"}
//@ status pending
void contract_fbf4c8034bc4cd6ef82e(type_b4603915560e3b14& self) noexcept;
}
