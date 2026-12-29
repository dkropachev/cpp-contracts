target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
%"struct.std::in_place_t" = type { i8 }
%"struct.executable_pilot::observation" = type { i8, i8, i8, i64, i64 }
%"class.seastar::gate" = type { ptr, i64, %"class.std::optional" }
%"class.std::optional" = type { %"struct.std::_Optional_base" }
%"struct.std::_Optional_base" = type { %"struct.std::_Optional_payload" }
%"struct.std::_Optional_payload" = type { %"struct.std::_Optional_payload.base", [7 x i8] }
%"struct.std::_Optional_payload.base" = type { %"struct.std::_Optional_payload_base.base" }
%"struct.std::_Optional_payload_base.base" = type <{ %"union.std::_Optional_payload_base<seastar::promise<>>::_Storage", i8 }>
%"union.std::_Optional_payload_base<seastar::promise<>>::_Storage" = type { %"class.seastar::promise" }
%"class.seastar::promise" = type { %"class.seastar::internal::promise_base_with_type", %"struct.seastar::future_state" }
%"class.seastar::internal::promise_base_with_type" = type { %"class.seastar::internal::promise_base" }
%"class.seastar::internal::promise_base" = type { ptr, ptr, ptr }
%"struct.seastar::future_state" = type { %"struct.seastar::future_state_base" }
%"struct.seastar::future_state_base" = type { %"union.seastar::future_state_base::any" }
%"union.seastar::future_state_base::any" = type { i64 }
%"class.seastar::future" = type { %"class.seastar::internal::future_base", %"struct.seastar::future_state" }
%"class.seastar::internal::future_base" = type { ptr }
%"struct.std::_Optional_payload_base" = type <{ %"union.std::_Optional_payload_base<seastar::promise<>>::_Storage", i8, [7 x i8] }>
%"class.std::__exception_ptr::exception_ptr" = type { ptr }
%"class.seastar::gate_closed_exception" = type { %"class.std::exception" }
%"class.std::exception" = type { ptr }
%"struct.seastar::internal::monostate" = type { i8 }
attributes #0 = { mustprogress noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { nounwind }
!6 = !{}
!7 = !{i64 8}

define dso_local void @_ZN16executable_pilot7observeERN7seastar4gateE(ptr dead_on_unwind noalias writable sret(%"struct.executable_pilot::observation") align 8 %0, ptr noundef nonnull align 8 dereferenceable(56) %1) #0 {
  %3 = alloca ptr, align 8
  %4 = alloca i8, align 1
  %5 = alloca i64, align 8
  %6 = alloca i8, align 1
  store ptr %1, ptr %3, align 8
  %7 = load ptr, ptr %3, align 8, !nonnull !6, !align !7
  %8 = call noundef zeroext i1 @_ZNK7seastar4gate9is_closedEv(ptr noundef nonnull align 8 dereferenceable(56) %7) #10
  %9 = zext i1 %8 to i8
  store i8 %9, ptr %4, align 1
  %10 = load ptr, ptr %3, align 8, !nonnull !6, !align !7
  %11 = call noundef i64 @_ZNK7seastar4gate9get_countEv(ptr noundef nonnull align 8 dereferenceable(56) %10) #10
  store i64 %11, ptr %5, align 8
  %12 = load ptr, ptr %3, align 8, !nonnull !6, !align !7
  %13 = call noundef zeroext i1 @_ZN7seastar4gate9try_enterEv(ptr noundef nonnull align 8 dereferenceable(56) %12) #10
  %14 = zext i1 %13 to i8
  store i8 %14, ptr %6, align 1
  %15 = getelementptr inbounds nuw %"struct.executable_pilot::observation", ptr %0, i32 0, i32 0
  %16 = load i8, ptr %6, align 1
  %17 = trunc i8 %16 to i1
  %18 = zext i1 %17 to i8
  store i8 %18, ptr %15, align 8
  %19 = getelementptr inbounds nuw %"struct.executable_pilot::observation", ptr %0, i32 0, i32 1
  %20 = load i8, ptr %4, align 1
  %21 = trunc i8 %20 to i1
  %22 = zext i1 %21 to i8
  store i8 %22, ptr %19, align 1
  %23 = getelementptr inbounds nuw %"struct.executable_pilot::observation", ptr %0, i32 0, i32 2
  %24 = load ptr, ptr %3, align 8, !nonnull !6, !align !7
  %25 = call noundef zeroext i1 @_ZNK7seastar4gate9is_closedEv(ptr noundef nonnull align 8 dereferenceable(56) %24) #10
  %26 = zext i1 %25 to i8
  store i8 %26, ptr %23, align 2
  %27 = getelementptr inbounds nuw %"struct.executable_pilot::observation", ptr %0, i32 0, i32 3
  %28 = load i64, ptr %5, align 8
  store i64 %28, ptr %27, align 8
  %29 = getelementptr inbounds nuw %"struct.executable_pilot::observation", ptr %0, i32 0, i32 4
  %30 = load ptr, ptr %3, align 8, !nonnull !6, !align !7
  %31 = call noundef i64 @_ZNK7seastar4gate9get_countEv(ptr noundef nonnull align 8 dereferenceable(56) %30) #10
  store i64 %31, ptr %29, align 8
  ret void
}

define linkonce_odr dso_local noundef zeroext i1 @_ZNK7seastar4gate9is_closedEv(ptr noundef nonnull align 8 dereferenceable(56) %0) #0 comdat align 2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw %"class.seastar::gate", ptr %3, i32 0, i32 2
  %5 = call noundef zeroext i1 @_ZNKSt8optionalIN7seastar7promiseIvEEEcvbEv(ptr noundef nonnull align 8 dereferenceable(40) %4) #10
  ret i1 %5
}

define linkonce_odr dso_local noundef i64 @_ZNK7seastar4gate9get_countEv(ptr noundef nonnull align 8 dereferenceable(56) %0) #0 comdat align 2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw %"class.seastar::gate", ptr %3, i32 0, i32 1
  %5 = load i64, ptr %4, align 8
  ret i64 %5
}

define linkonce_odr dso_local noundef zeroext i1 @_ZN7seastar4gate9try_enterEv(ptr noundef nonnull align 8 dereferenceable(56) %0) #0 comdat align 2 {
  %2 = alloca ptr, align 8
  %3 = alloca i8, align 1
  store ptr %0, ptr %2, align 8
  %4 = load ptr, ptr %2, align 8
  %5 = getelementptr inbounds nuw %"class.seastar::gate", ptr %4, i32 0, i32 2
  %6 = call noundef zeroext i1 @_ZNKSt8optionalIN7seastar7promiseIvEEEcvbEv(ptr noundef nonnull align 8 dereferenceable(40) %5) #10
  %7 = xor i1 %6, true
  %8 = zext i1 %7 to i8
  store i8 %8, ptr %3, align 1
  %9 = load i8, ptr %3, align 1
  %10 = trunc i8 %9 to i1
  br i1 %10, label %11, label %15

11:                                               ; preds = %1
  %12 = getelementptr inbounds nuw %"class.seastar::gate", ptr %4, i32 0, i32 1
  %13 = load i64, ptr %12, align 8
  %14 = add i64 %13, 1
  store i64 %14, ptr %12, align 8
  br label %15

15:                                               ; preds = %11, %1
  %16 = load i8, ptr %3, align 1
  %17 = trunc i8 %16 to i1
  ret i1 %17
}

define linkonce_odr dso_local noundef zeroext i1 @_ZNKSt8optionalIN7seastar7promiseIvEEEcvbEv(ptr noundef nonnull align 8 dereferenceable(40) %0) #0 comdat align 2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = load ptr, ptr %2, align 8
  %4 = call noundef zeroext i1 @_ZNKSt14_Optional_baseIN7seastar7promiseIvEELb0ELb0EE13_M_is_engagedEv(ptr noundef nonnull align 8 dereferenceable(40) %3) #10
  ret i1 %4
}

define linkonce_odr dso_local noundef zeroext i1 @_ZNKSt14_Optional_baseIN7seastar7promiseIvEELb0ELb0EE13_M_is_engagedEv(ptr noundef nonnull align 8 dereferenceable(40) %0) #0 comdat align 2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = load ptr, ptr %2, align 8
  %4 = getelementptr inbounds nuw %"struct.std::_Optional_base", ptr %3, i32 0, i32 0
  %5 = getelementptr inbounds nuw %"struct.std::_Optional_payload_base", ptr %4, i32 0, i32 1
  %6 = load i8, ptr %5, align 8
  %7 = trunc i8 %6 to i1
  ret i1 %7
}
