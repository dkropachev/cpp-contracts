// Adjacent source contract declarations. Implementations remain in the original source.
#pragma once
namespace cpp_contract_sidecars {
// symbolic C++ type: lifetime_fixture::ImplicitChild
struct type_0b10bd7f003e20e0;
// symbolic C++ type: lifetime_fixture::DoubleThrowingParent
struct type_0e101d1eac471551;
// symbolic C++ type: lifetime_fixture::MovingOuter
struct type_10591a1dada3721c;
// symbolic C++ type: lifetime_fixture::FailedConstruction
struct type_208aaee90d686549;
// symbolic C++ type: lifetime_fixture::MissingCleanup
struct type_3651d34f7a2ddf4a;
// symbolic C++ type: lifetime_fixture::NestedRecord
struct type_38795a9e6c23bb6f;
// symbolic C++ type: lifetime_fixture::DoubleCleanup
struct type_39c0bbc55e372097;
// symbolic C++ type: lifetime_fixture::BrokenMove
struct type_3c040ac7d07dbad7;
// symbolic C++ type: Owner &&
struct type_400aff046a0f5b3b;
// symbolic C++ type: lifetime_fixture::BrokenOuterMove
struct type_44cbb14d4d7475c7;
// symbolic C++ type: lifetime_fixture::Outer
struct type_4caa4fc2ab31eba6;
// symbolic C++ type: lifetime_fixture::ThrowingCleanup
struct type_52dbb44a7ee5f026;
// symbolic C++ type: lifetime_fixture::Owner
struct type_55ff8c101db15935;
// symbolic C++ type: BrokenMove &&
struct type_5add35e5c4d77de9;
// symbolic C++ type: lifetime_fixture::DefaultMembers
struct type_61964c65591d5240;
// symbolic C++ type: lifetime_fixture::FailingChild
struct type_63049200251cb0c7;
// symbolic C++ type: lifetime_fixture::BadDefault
struct type_8e819cd96435cf17;
// symbolic C++ type: BrokenOuterMove &&
struct type_939966f00f2beca8;
// symbolic C++ type: lifetime_fixture::Inner
struct type_c5699618bd558197;
// symbolic C++ type: lifetime_fixture::ThrowingParent
struct type_d08818973eb6210d;
// symbolic C++ type: MovingOuter &&
struct type_d2f338f04541d3c1;
// symbolic C++ type: lifetime_fixture::LaterInitializationFailure
struct type_d840ec69e4e0dec2;
// symbolic C++ type: lifetime_fixture::BitFieldRecord
struct type_f0e124f2eec0e7f8;
// symbolic C++ type: unsigned int *
struct type_feeeb511e27c86e9;

//@ type {"cpp": "lifetime_fixture::ImplicitChild", "id": "fa8c2575d3e7185d1056f857986f76cff84a6f45462d69883dabd827e5835ecb", "location": {"column": 8, "file": "src/cases.cc", "line": 263, "offset": 8961}}
struct record_fa8c2575d3e7185d1056;

//@ type {"cpp": "lifetime_fixture::BrokenOuterMove", "id": "b5e401d64b9923fc4fd5dbe427bd83f75d2e344ac1084c091dd9e3536476d43a", "location": {"column": 8, "file": "src/cases.cc", "line": 246, "offset": 8449}}
struct record_b5e401d64b9923fc4fd5;

//@ type {"cpp": "lifetime_fixture::DoubleThrowingParent", "id": "d98bd151073c487646714d772fab91dc311a3cf79ab4310fa7ab41f214b7f018", "location": {"column": 8, "file": "src/cases.cc", "line": 240, "offset": 8163}}
struct record_d98bd151073c48764671;

//@ type {"cpp": "lifetime_fixture::ThrowingParent", "id": "23dc51fb28bf15546f266671cd5591d97bf639afda1b38dacaf6c3e3dd16a8f8", "location": {"column": 8, "file": "src/cases.cc", "line": 229, "offset": 7762}}
struct record_23dc51fb28bf15546f26;

//@ type {"cpp": "lifetime_fixture::LaterInitializationFailure", "id": "4c7cef5e3c9a688dfeb64bb457e5847508636788a2799c2d4a10d175889d07a2", "location": {"column": 8, "file": "src/cases.cc", "line": 215, "offset": 7218}}
struct record_4c7cef5e3c9a688dfeb6;

//@ type {"cpp": "lifetime_fixture::FailingChild", "id": "6dc92d4ae0ae26a6a431d73065f5953e147384ecf204a529396d871f8f90b0c4", "location": {"column": 8, "file": "src/cases.cc", "line": 210, "offset": 7055}}
struct record_6dc92d4ae0ae26a6a431;

//@ type {"cpp": "lifetime_fixture::MovingOuter", "id": "6ec3a213344d5e842840846c11d68364ed3c4c07a66ac75266365ea18e4ac5dc", "location": {"column": 8, "file": "src/cases.cc", "line": 193, "offset": 6428}}
struct record_6ec3a213344d5e842840;

//@ type {"cpp": "lifetime_fixture::Outer", "id": "337f82cf97864cc7f39477d95ca9d37cd25a29b343d6d943927439325c166ee3", "location": {"column": 8, "file": "src/cases.cc", "line": 187, "offset": 6241}}
struct record_337f82cf97864cc7f394;

//@ type {"cpp": "lifetime_fixture::Inner", "id": "3069e139b866a245f3d1f2b53aa10db00cae58f5401bed69163c057a570c687a", "location": {"column": 8, "file": "src/cases.cc", "line": 182, "offset": 6143}}
struct record_3069e139b866a245f3d1;

//@ type {"cpp": "lifetime_fixture::BitFieldRecord", "id": "343834dcb807173847e48171a503efd7b26e903b9769d7abb82eb899c7e43b97", "location": {"column": 8, "file": "src/cases.cc", "line": 166, "offset": 5700}}
struct record_343834dcb807173847e4;

//@ type {"cpp": "lifetime_fixture::BadDefault", "id": "263dff3772079787407eb0cc266f6d4802de9c470fbd180421124dbab5ea922b", "location": {"column": 8, "file": "src/cases.cc", "line": 159, "offset": 5506}}
struct record_263dff3772079787407e;

//@ type {"cpp": "lifetime_fixture::DefaultMembers", "id": "55ce51820a143e3e93d5e3ceaa5c62fac6445a7e4c306d7656d418d6cd9e97e9", "location": {"column": 8, "file": "src/cases.cc", "line": 116, "offset": 3966}}
struct record_55ce51820a143e3e93d5;

//@ type {"cpp": "lifetime_fixture::NestedRecord", "id": "811ee0f829b238817ed85a166453b907574b21b39db7f06bf72984ef748cd0b5", "location": {"column": 8, "file": "src/cases.cc", "line": 109, "offset": 3712}}
struct record_811ee0f829b238817ed8;

//@ type {"cpp": "lifetime_fixture::ThrowingCleanup", "id": "ea1c8650fc5b8b0d17600e2e2754f731f0750002b158a4ce22ff5d073e53803c", "location": {"column": 8, "file": "src/cases.cc", "line": 93, "offset": 3263}}
struct record_ea1c8650fc5b8b0d1760;

//@ type {"cpp": "lifetime_fixture::FailedConstruction", "id": "43e507ac7964e89d3e9bef5deefb14b8998bdfad004d93562f0332677e3396aa", "location": {"column": 8, "file": "src/cases.cc", "line": 76, "offset": 2399}}
struct record_43e507ac7964e89d3e9b;

//@ type {"cpp": "lifetime_fixture::BrokenMove", "id": "4cd591c154bbb29ebb9d9763b4450b2577903bfcad0a55e1cb5f13b290f7d683", "location": {"column": 8, "file": "src/cases.cc", "line": 59, "offset": 1945}}
//@ ghost owns(self.resource)
struct record_4cd591c154bbb29ebb9d;

//@ type {"cpp": "lifetime_fixture::MissingCleanup", "id": "bd289a9bc00857001aae584acd47d10812f6f069949986f2e63a9ac053cb3bde", "location": {"column": 8, "file": "src/cases.cc", "line": 53, "offset": 1754}}
struct record_bd289a9bc00857001aae;

//@ type {"cpp": "lifetime_fixture::DoubleCleanup", "id": "5f70ec9237529f9a2b39cb7b831d9d3b27d47e81446b22f168313e7e93973159", "location": {"column": 8, "file": "src/cases.cc", "line": 47, "offset": 1533}}
struct record_5f70ec9237529f9a2b39;

//@ type {"cpp": "lifetime_fixture::Owner", "id": "3d68f70d8ff06ac1297c36ec27a6b7e80bf3d987ea65516f03e557b89d08aded", "location": {"column": 8, "file": "src/cases.cc", "line": 3, "offset": 114}}
//@ invariant self.state <= 1
//@ ghost owns(self.resource)
struct record_3d68f70d8ff06ac1297c;

//@ target lifetime_fixture::nested_double_cleanup(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_007c9756ae4b1a3c7ce7(unsigned int input);

//@ target lifetime_fixture::default_uninitialized()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_07fef0b05a28f8f480b0();

//@ target lifetime_fixture::unresolved_child_constructor()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_0a57eac6468cfac5a714();

//@ target lifetime_fixture::missing_return(bool)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_0dcbbc6ace8bea2c6170(bool return_value);

//@ target lifetime_fixture::ThrowingParent::ThrowingParent(unsigned int, unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_0dcd10e09a5024bda0fe(type_d08818973eb6210d& self, unsigned int input, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::BrokenOuterMove::BrokenOuterMove(lifetime_fixture::BrokenOuterMove &&)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_103239fdd05cd448e4dc(type_44cbb14d4d7475c7& self, type_939966f00f2beca8 other);

//@ target lifetime_fixture::FailingChild::FailingChild(unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_12451d7126c5c0724489(type_63049200251cb0c7& self, type_feeeb511e27c86e9 cleanups);

//@ target lifetime_fixture::Owner::~Owner() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_15a1518cbd079073e30c(type_55ff8c101db15935& self) noexcept;

//@ target lifetime_fixture::partial_record()
//@ status ready
//@ requires true
//@ ensures result == 0
//@ throws true
//@ modifies nothing
unsigned int contract_1a47a625e83673bbdc69();

//@ target lifetime_fixture::nested_move(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_1c2d54bbe449fed9555f(unsigned int input);

//@ target lifetime_fixture::Owner::Owner(lifetime_fixture::Owner &&)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_20d1ed6c8bbf421226ce(type_55ff8c101db15935& self, type_400aff046a0f5b3b other);

//@ target lifetime_fixture::nested_destructor_exception(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_269ee33e65605936c6c8(unsigned int input);

//@ target lifetime_fixture::default_observe_twice(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 2
//@ throws false
//@ modifies nothing
unsigned int contract_284c07805efbf2a92a5f(unsigned int value);

//@ target lifetime_fixture::DoubleThrowingParent::~DoubleThrowingParent()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_2a59360caaa245e45d60(type_0e101d1eac471551& self);

//@ target lifetime_fixture::default_twice(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 4
//@ throws false
//@ modifies nothing
unsigned int contract_2bf762e5cedb6c814967(unsigned int value);

//@ target lifetime_fixture::exception_payload(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == old(value)
//@ throws true
//@ modifies nothing
unsigned int contract_2cad174d50180db2d0cf(unsigned int value);

//@ target lifetime_fixture::bitfield_record()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_2dcbcd0db4071bf0394d();

//@ target lifetime_fixture::transfer(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == old(value)
//@ throws true
//@ modifies nothing
unsigned int contract_2e6187063bd669c57cba(unsigned int value);

//@ target lifetime_fixture::BitFieldRecord::BitFieldRecord()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_2ea67a1204704abde3fe(type_f0e124f2eec0e7f8& self);

//@ target lifetime_fixture::FailingChild::~FailingChild() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_33228577eb56fa3d4b39(type_63049200251cb0c7& self) noexcept;

//@ target lifetime_fixture::default_value()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_3bc29e60d733465c3449();

//@ target lifetime_fixture::Outer::~Outer() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_3e88d0a17f90ee6abb92(type_4caa4fc2ab31eba6& self) noexcept;

//@ target lifetime_fixture::default_override(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == old(value)
//@ throws false
//@ modifies nothing
unsigned int contract_407c7d9d970bb2c3238b(unsigned int value);

//@ target lifetime_fixture::dangling_parameter(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
type_feeeb511e27c86e9 contract_4325f943a68afc74ea7f(unsigned int value);

//@ target lifetime_fixture::DoubleCleanup::DoubleCleanup()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_4b68b12f08e8943607a8(type_39c0bbc55e372097& self);

//@ target lifetime_fixture::BrokenOuterMove::BrokenOuterMove()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_4eb07f0d96cefe72c833(type_44cbb14d4d7475c7& self);

//@ target lifetime_fixture::BrokenMove::BrokenMove()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_4f8a188e94ee509416a5(type_3c040ac7d07dbad7& self);

//@ target lifetime_fixture::Owner::get() const
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_50253d146c69b99f8251(const type_55ff8c101db15935& self);

//@ target lifetime_fixture::destructor_exception()
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_52351afead415fbd0c03();

//@ target lifetime_fixture::allocation_catch(unsigned int)
//@ status ready
//@ requires true
//@ ensures result <= 1
//@ throws true
//@ modifies nothing
unsigned int contract_525f808796ed123ff202(unsigned int value);

//@ target lifetime_fixture::FailedConstruction::FailedConstruction()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_543a98f7503fffba3240(type_208aaee90d686549& self);

//@ target lifetime_fixture::nested(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 2
//@ throws true
//@ modifies nothing
unsigned int contract_5f5810d921cf4e79a105(unsigned int value);

//@ target lifetime_fixture::MissingCleanup::~MissingCleanup() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_5f5b04b2f7ab9fc79317(type_3651d34f7a2ddf4a& self) noexcept;

//@ target lifetime_fixture::parameter_uaf(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_62880d0bbee905eee6e2(unsigned int value);

//@ target lifetime_fixture::BitFieldRecord::~BitFieldRecord() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_6c2263d8feeae21cde9a(type_f0e124f2eec0e7f8& self) noexcept;

//@ target lifetime_fixture::missing_cleanup()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_6c52ed620576486f4b4b();

//@ target lifetime_fixture::exceptional(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_738e95b3075b68f28513(unsigned int value);

//@ target lifetime_fixture::DefaultMembers::DefaultMembers(unsigned int, unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_74b9972c5791baad0e2c(type_61964c65591d5240& self, unsigned int input, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::nested_subobject(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == old(input)
//@ throws true
//@ modifies nothing
unsigned int contract_75ed102b8188d4709faa(unsigned int input);

//@ target lifetime_fixture::LaterInitializationFailure::LaterInitializationFailure(unsigned int, unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_773a860b782d8fb3f949(type_d840ec69e4e0dec2& self, unsigned int input, type_feeeb511e27c86e9 cleanups);

//@ target lifetime_fixture::loop_cleanup(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1 && value == 2
//@ throws true
//@ modifies nothing
//@ loop-invariant 0 : value <= 2
unsigned int contract_7973717da5ebcf8d3070(unsigned int value);

//@ target lifetime_fixture::double_exception()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_7a4c58048a3985a2e9f9();

//@ target lifetime_fixture::Inner::Inner(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_822b3050b25b4c79543f(type_c5699618bd558197& self, unsigned int input);

//@ target lifetime_fixture::use_after_lifetime()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_84568de62165652d6c2d();

//@ target lifetime_fixture::double_cleanup()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_883bea6b54b3343981c9();

//@ target lifetime_fixture::nested_initializer_failure(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_8958cd02b78774eb576b(unsigned int input);

//@ target lifetime_fixture::MissingCleanup::MissingCleanup()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_8ac427f5cda7c609a809(type_3651d34f7a2ddf4a& self);

//@ target lifetime_fixture::ThrowingCleanup::ThrowingCleanup(unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_8baccac7880c5f786f26(type_52dbb44a7ee5f026& self, type_feeeb511e27c86e9 value);

//@ target lifetime_fixture::default_observe(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws false
//@ modifies nothing
unsigned int contract_8f10531f3aa1687b8a2c(unsigned int value);

//@ target lifetime_fixture::BrokenOuterMove::~BrokenOuterMove() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_90f3cd80c502c6f25e14(type_44cbb14d4d7475c7& self) noexcept;

//@ target lifetime_fixture::nonvoid_fallthrough(bool)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_9a0acb8779fbcafd29fa(bool return_value);

//@ target lifetime_fixture::DoubleCleanup::~DoubleCleanup() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_9b548474d91ff9dcef45(type_39c0bbc55e372097& self) noexcept;

//@ target lifetime_fixture::nested_double_exception()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_9bae34f3acd08fe8166e();

//@ target lifetime_fixture::DefaultMembers::DefaultMembers(unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_a2407f5fc718cfd075c5(type_61964c65591d5240& self, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::explode(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_a407cee8f2e6a21926f6(unsigned int value);

//@ target lifetime_fixture::initializer_failure()
//@ status ready
//@ requires true
//@ ensures result == 5
//@ throws true
//@ modifies nothing
unsigned int contract_a7bd9c0ba3a76119023d();

//@ target lifetime_fixture::MovingOuter::~MovingOuter() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_a8e716974d2db35e30f7(type_10591a1dada3721c& self) noexcept;

//@ target lifetime_fixture::zero_argument_cleanup()
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_adba3a9b37beccfdb1ed();

//@ target lifetime_fixture::Outer::Outer(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_b0d57f82f395edca838e(type_4caa4fc2ab31eba6& self, unsigned int input);

//@ target lifetime_fixture::constructor_failure()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_b419fed32c1d72b839cb();

//@ target lifetime_fixture::ImplicitChild::~ImplicitChild() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_ba2d738c3db93eeb9d17(type_0b10bd7f003e20e0& self) noexcept;

//@ target lifetime_fixture::Owner::Owner(unsigned int, unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_ba8a95773276dbef4f00(type_55ff8c101db15935& self, unsigned int value, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::DefaultMembers::~DefaultMembers() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_baddc352986d9afc2235(type_61964c65591d5240& self) noexcept;

//@ target lifetime_fixture::NestedRecord::NestedRecord(unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_bc00cd583342906f7dcd(type_38795a9e6c23bb6f& self, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::Inner::~Inner() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_bc3d394c7588e73a7a28(type_c5699618bd558197& self) noexcept;

//@ target lifetime_fixture::LaterInitializationFailure::~LaterInitializationFailure() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_bdcf3ea8f6bfbc14e0bd(type_d840ec69e4e0dec2& self) noexcept;

//@ target lifetime_fixture::ThrowingCleanup::~ThrowingCleanup()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_bf588d8f80b5ab65afda(type_52dbb44a7ee5f026& self);

//@ target lifetime_fixture::NestedRecord::~NestedRecord() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_c6c42b7304996576c446(type_38795a9e6c23bb6f& self) noexcept;

//@ target lifetime_fixture::nested_broken_ownership()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_d0721b6a6baffe7800c1();

//@ target lifetime_fixture::MovingOuter::MovingOuter(unsigned int, unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_d1e7821569903fa9c778(type_10591a1dada3721c& self, unsigned int input, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::default_catch(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 41
//@ throws false
//@ modifies nothing
unsigned int contract_d2f827f393a2c79f31c7(unsigned int value);

//@ target lifetime_fixture::default_defaults(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 2
//@ throws false
//@ modifies nothing
unsigned int contract_d547eaa54d7914e7a61b(unsigned int value);

//@ target lifetime_fixture::MovingOuter::MovingOuter(lifetime_fixture::MovingOuter &&)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_d61faf24cff521a41db8(type_10591a1dada3721c& self, type_d2f338f04541d3c1 other);

//@ target lifetime_fixture::BrokenMove::BrokenMove(lifetime_fixture::BrokenMove &&)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_d6e9193091ab93cf8d22(type_3c040ac7d07dbad7& self, type_5add35e5c4d77de9 other);

//@ target lifetime_fixture::escaping_payload(unsigned int)
//@ status ready
//@ requires true
//@ ensures true
//@ throws unsigned int : exception == value
//@ modifies nothing
unsigned int contract_d7e34e258681e03e868c(unsigned int value);

//@ target lifetime_fixture::BadDefault::BadDefault()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_dae2fbd3f683818198fb(type_8e819cd96435cf17& self);

//@ target lifetime_fixture::ThrowingParent::~ThrowingParent()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_de8228cebb9e2522d945(type_d08818973eb6210d& self);

//@ target lifetime_fixture::BadDefault::~BadDefault() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_e13567ff79dd80500b49(type_8e819cd96435cf17& self) noexcept;

//@ target lifetime_fixture::broken_ownership()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
unsigned int contract_e2e349e58853c0b43e64();

//@ target lifetime_fixture::normal(unsigned int)
//@ status ready
//@ requires true
//@ ensures result == 1
//@ throws true
//@ modifies nothing
unsigned int contract_e38e504a75ba40bd18fc(unsigned int value);

//@ target lifetime_fixture::BrokenMove::~BrokenMove() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_e9b7b1301cfaa98f63a6(type_3c040ac7d07dbad7& self) noexcept;

//@ target lifetime_fixture::DoubleThrowingParent::DoubleThrowingParent(unsigned int *)
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_ebf5ffb501345a2e6ca4(type_0e101d1eac471551& self, type_feeeb511e27c86e9 count);

//@ target lifetime_fixture::ImplicitChild::ImplicitChild()
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_f522b06abf861ba082c8(type_0b10bd7f003e20e0& self);

//@ target lifetime_fixture::FailedConstruction::~FailedConstruction() noexcept
//@ status ready
//@ requires true
//@ ensures true
//@ throws true
//@ modifies nothing
void contract_f78047077d295c0ca263(type_208aaee90d686549& self) noexcept;
}
