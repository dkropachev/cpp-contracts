target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C++ TBAA"}
!9 = !{!10, !11, i64 32}
!10 = !{!"_ZTSSt22_Optional_payload_baseIN7seastar7promiseIvEEE", !7, i64 0, !11, i64 32}
!11 = !{!"bool", !7, i64 0}
!12 = !{i8 0, i8 2}
!13 = !{}
!14 = !{!15, !16, i64 8}
!15 = !{!"_ZTSN7seastar4gateE", !16, i64 8, !17, i64 16}
!16 = !{!"long", !7, i64 0}
!17 = !{!"_ZTSSt8optionalIN7seastar7promiseIvEEE", !18, i64 0}
!18 = !{!"_ZTSSt14_Optional_baseIN7seastar7promiseIvEELb0ELb0EE", !19, i64 0}
!19 = !{!"_ZTSSt17_Optional_payloadIN7seastar7promiseIvEELb0ELb0ELb0EE", !20, i64 0}
!20 = !{!"_ZTSSt17_Optional_payloadIN7seastar7promiseIvEELb1ELb0ELb0EE", !10, i64 0}
!21 = !{!22, !11, i64 0}
!22 = !{!"_ZTSN16executable_pilot11observationE", !11, i64 0, !11, i64 1, !11, i64 2, !16, i64 8, !16, i64 16}
!23 = !{!22, !11, i64 1}
!24 = !{!22, !11, i64 2}
!25 = !{!22, !16, i64 8}
!26 = !{!22, !16, i64 16}

define dso_local void @_ZN16executable_pilot7observeERN7seastar4gateE(ptr dead_on_unwind noalias writable writeonly sret(%"struct.executable_pilot::observation") align 8 captures(none) initializes((0, 3), (8, 24)) %0, ptr noundef nonnull align 8 captures(none) dereferenceable(56) %1) local_unnamed_addr #0 {
  %3 = getelementptr inbounds nuw i8, ptr %1, i64 48
  %4 = load i8, ptr %3, align 8, !tbaa !9, !range !12, !noundef !13
  %5 = trunc nuw i8 %4 to i1
  %6 = getelementptr inbounds nuw i8, ptr %1, i64 8
  %7 = load i64, ptr %6, align 8, !tbaa !14
  br i1 %5, label %10, label %8

8:                                                ; preds = %2
  %9 = add i64 %7, 1
  store i64 %9, ptr %6, align 8, !tbaa !14
  br label %10

10:                                               ; preds = %2, %8
  %11 = phi i64 [ %7, %2 ], [ %9, %8 ]
  %12 = xor i8 %4, 1
  store i8 %12, ptr %0, align 8, !tbaa !21
  %13 = getelementptr inbounds nuw i8, ptr %0, i64 1
  store i8 %4, ptr %13, align 1, !tbaa !23
  %14 = getelementptr inbounds nuw i8, ptr %0, i64 2
  store i8 %4, ptr %14, align 2, !tbaa !24
  %15 = getelementptr inbounds nuw i8, ptr %0, i64 8
  store i64 %7, ptr %15, align 8, !tbaa !25
  %16 = getelementptr inbounds nuw i8, ptr %0, i64 16
  store i64 %11, ptr %16, align 8, !tbaa !26
  ret void
}
