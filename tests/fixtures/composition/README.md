# Closed-call composition fixture

This is a Rattle backend fixture, not a counterpart that certifies C++ source.
It has not yet run with the accepted full Rattle environment. Its syntax,
proofs, linking and native result remain unexamined until that run succeeds.

The intended checked path is main → bridge::forward → leaf::identity, with
separate library crates and an observable process result of 17. A real verdict
must discharge both callee contracts, exact declarations and the whole-program
closedness condition. The emitted executable also needs the actual backend
and process theorem. Hashes or a successful native run do not fill either gap.

Materialize this directory into a fresh build directory. Add a MODULE.bazel
with an exact local_path_override for the pinned Rattle source, then retain
the exact generated module and Bazel configuration with the build receipt.
Do not build in this committed source directory.

Required checks when the full environment is accepted:

- Dev and O3 verdicts and complete action/input/output capture.
- Actual executable exit result 17 as a supplement to the checked main claim.
- A changed leaf body returning 18 fails its identity proof.
- A missing leaf definition, mismatched imported signature or unsupported
  foreign implementation receives no closed-program executable guarantee.
- Runtime, input order, ABI/model or executable-byte changes invalidate the
  corresponding captured evidence.

The backend may permit stack/table overflow. A successful result for this run
does not prove a resource bound, fairness or eventual completion in all runs.
