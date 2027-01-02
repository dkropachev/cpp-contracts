use super::*;
use crate::exec_cmd::{
    replay_rust_m2_antt_certificate, run_rust_m2_pipeline, validate_rust_m2_receipt,
};
use contracts_antt::AnTTToolchain;
use std::{fs, process::Command};

// Build ordinary Cargo functions. Assertions below refer to the observed
// lowering classes and instructions, never to a rustc name or byte offset.
const SOURCE: &str = r#"
#[inline(never)]
pub fn branch(pair:&mut (u64,u64), limit:u64)->u64 {
    let saved=pair.0;
    if saved<limit { pair.1=limit; saved } else { pair.0=limit; pair.1 }
}

#[inline(always)]
fn transform(value:u64,counter:u64)->u64 { value ^ counter }

#[inline(never)]
pub fn fold(buf:&[u64],mut x:u64)->u64{
    for value in buf {
        x=transform(x,*value)>>2;
        if x==0 {break}
    }
    x
}

pub trait Service {fn request(&mut self,n:u64)->u64;}
#[inline(never)]
pub fn indirect(s:&mut dyn Service,n:u64)->u64{s.request(n)}

use std::{task::{Context,Poll},pin::Pin,future::Future};
pub struct Stage(pub u64);
impl Future for Stage{
    type Output=();
    #[inline(never)]
    fn poll(mut self:Pin<&mut Self>,_cx:&mut Context<'_>)->Poll<()> {
        if self.0<2 {self.0+=1;Poll::Pending} else { Poll::Ready(()) }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    struct Local;
    impl Service for Local{fn request(&mut self,n:u64)->u64{n^7}}

    #[test]
    fn actions(){
        let mut pair=(1,2);
        assert_eq!(branch(&mut pair,8),1);
        assert_eq!(branch(&mut pair,0),8);
        assert_eq!(pair,(0,8));
        assert_eq!(fold(&[],11),11);
        assert_eq!(fold(&[2,16,4],3),0);
        assert_eq!(fold(&[6,64],10),16);
        assert_eq!(indirect(&mut Local,3),4);
        let mut f=Stage(0);
        let mut cx=Context::from_waker(std::task::Waker::noop());
        for state in 1..=2 {
            assert!(Pin::new(&mut f).poll(&mut cx).is_pending());
            assert_eq!(f.0,state);
        }
        assert!(Pin::new(&mut f).poll(&mut cx).is_ready());
    }
}
"#;

#[test]
#[ignore = "requires the pinned compiler driver and both AnTT kernels"]
fn changes_to_optimized_mir_machine_transfers_are_rejected() {
    let work = tempfile::tempdir().unwrap();
    let root = work.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"
[package]
name="machine_checks"
version="0.1.0"
edition="2021"
"#,
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), SOURCE).unwrap();
    let cargo = |args: &[&str]| {
        assert!(Command::new("cargo")
            .arg("+nightly-2026-08-20")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success())
    };
    cargo(&["generate-lockfile", "--offline"]);
    for mode in ["dev", "release"] {
        cargo(&["test", "--offline", "--locked", "--lib", "--profile", mode]);
    }
    let tc = AnTTToolchain::discover().unwrap();
    let build = || {
        run_rust_m2_pipeline(
            None,
            root,
            Path::new("Cargo.toml"),
            "machine_checks",
            &["rust-dev".into(), "rust-release".into()],
            &[],
            false,
            None,
            Some(&tc),
        )
        .unwrap()
    };
    let receipt = build();
    validate_rust_m2_receipt(&receipt).unwrap();
    let ar = receipt.antt_receipt.as_ref().unwrap();
    assert!(ar.dual_kernel.saw_kernel_new && ar.dual_kernel.saw_kernel_proved);
    assert_eq!(
        ar.dual_kernel.shown_theorems.len(),
        ar.dual_kernel.axioms_none_count
    );
    assert!(ar
        .oantt_digests
        .values()
        .all(|o| o.holes_count == 0 && o.axioms_count == 0));
    for p in &receipt.profiles {
        assert_eq!(p.executable_unproved_341, p.total_mir_functions);
        assert_eq!(p.llvm_to_machine.len(), p.llvm_instances.len());
        assert!(p.llvm_to_machine.iter().any(
            |r| matches!(&r.outcome, Outcome::Paths { relation, .. } if relation.abi == Abi::Pair)
        ));
        for r in &p.llvm_to_machine {
            if let Outcome::Paths { relation, code, .. } = &r.outcome {
                assert_eq!(relation.machine, relation.llvm);
                assert_eq!(relation.instructions.first().unwrap().offset, 0);
                assert_eq!(relation.instructions.last().unwrap().end, code.text.len());
                assert!(relation
                    .instructions
                    .windows(2)
                    .all(|v| v[0].end == v[1].offset));
                eprintln!(
                    "{} {} {:?} {} {} instructions, member {}..{}",
                    p.profile,
                    r.definition,
                    relation.abi,
                    code.function.bytes_sha256,
                    relation.instructions.len(),
                    code.member.offset,
                    code.member.end
                );
            }
        }
    }
    let release = &receipt.profiles[1];
    let find = |abi: Abi| {
        release
            .llvm_to_machine
            .iter()
            .position(
                |r| matches!(&r.outcome, Outcome::Paths { relation, .. } if relation.abi == abi),
            )
            .unwrap_or_else(|| panic!("missing {abi:?} in {:?}", release.llvm_to_machine))
    };
    let Outcome::Paths {
        extra: Some(extra),
        relation,
        ..
    } = &release.llvm_to_machine[find(Abi::Slice)].outcome
    else {
        unreachable!()
    };
    assert!(
        extra
            .origin
            .inlined
            .iter()
            .any(|id| release.mir_to_llvm.contains_key(id)),
        "missing compiler-resolved inline callee"
    );
    assert!(relation.loop_header.is_some() && relation.machine.step.is_some());
    let dispatch = &release.llvm_to_machine[find(Abi::Dispatch)];
    assert_eq!(dispatch.status, ProofStatus::Conditional);
    assert!(proved_code(dispatch).is_none());
    let mut promoted = receipt.profiles.clone();
    promoted[1].llvm_to_machine[find(Abi::Dispatch)].status = ProofStatus::Proved;
    assert!(replay_rust_m2_antt_certificate(&tc, &promoted)
        .unwrap_err()
        .contains(&dispatch.definition));
    let encoded = serde_json::to_vec(&receipt).unwrap();
    validate_rust_m2_receipt(&serde_json::from_slice(&encoded).unwrap()).unwrap();
    assert_eq!(receipt.receipt_sha256, build().receipt_sha256);
    let mut omitted = receipt.profiles.clone();
    omitted[1].llvm_to_machine.pop();
    assert!(replay_rust_m2_antt_certificate(&tc, &omitted)
        .unwrap_err()
        .contains("incomplete object"));
    let mut reduced = receipt.profiles.clone();
    let k = find(Abi::Slice);
    reduced[1].llvm_to_machine.remove(k);
    reduced[1].llvm_instances.remove(k);
    assert!(replay_rust_m2_antt_certificate(&tc, &reduced)
        .unwrap_err()
        .contains("changed codegen inventory"));
    eprintln!(
        "matched fresh builds {} ({} theorems)",
        receipt.receipt_sha256,
        ar.dual_kernel.shown_theorems.len()
    );

    // Change actual instruction bytes and refresh the byte digest, first
    // with a stale graph and then after reinterpreting the mutated transfer.
    // A valid alternative graph must still satisfy the independent LLVM goal.
    for (abi, change) in [
        (Abi::Pair, "invert jump"),
        (Abi::Pair, "move store"),
        (Abi::Slice, "change cursor"),
        (Abi::Slice, "change inline shift"),
        (Abi::Dispatch, "omit target"),
        (Abi::Dispatch, "replace slot"),
        (Abi::Poll, "redirect resume"),
    ] {
        let k = find(abi);
        let id = &release.llvm_to_machine[k].definition;
        let mut modified = receipt.profiles.clone();
        let Outcome::Paths { code, relation, .. } = &mut modified[1].llvm_to_machine[k].outcome
        else {
            unreachable!()
        };
        let ins = &relation.instructions;
        let text = &mut code.text;
        match change {
            "invert jump" => {
                let j = ins.iter().find(|i| i.successors.len() == 2).unwrap();
                assert_eq!(j.end - j.offset, 2);
                text[j.offset] ^= 1;
            }
            "move store" => {
                let store = ins
                    .iter()
                    .find(|i| {
                        text[i.offset..i.end].starts_with(&[0x48, 0x89]) && text[i.end - 1] == 8
                    })
                    .unwrap();
                text[store.end - 1] = 0;
            }
            "change cursor" => {
                let add = ins.iter().find(|i| i.mnemonic == "add").unwrap();
                assert_eq!(text[add.end - 1], 8);
                text[add.end - 1] = 16;
            }
            "change inline shift" => {
                let shift = ins.iter().find(|i| i.mnemonic == "shr").unwrap();
                assert_eq!(text[shift.end - 1], 2);
                text[shift.end - 1] = 3;
            }
            "omit target" => {
                text.truncate(ins.last().unwrap().offset);
                code.function.size = text.len();
            }
            "replace slot" => {
                let jump = ins.last().unwrap();
                assert_eq!(text[jump.end - 1], 24);
                text[jump.end - 1] = 32;
            }
            "redirect resume" => {
                let j = ins.iter().find(|i| i.successors.len() == 2).unwrap();
                let store = ins
                    .iter()
                    .find(|i| i.offset > j.offset && i.mnemonic == "mov")
                    .unwrap();
                // Skip the state increment and land on the write.
                text[j.end - 1] = (store.offset - j.end).try_into().unwrap();
            }
            _ => unreachable!(),
        }
        code.function.bytes_sha256 = sha256_bytes(text);
        let error = replay_rust_m2_antt_certificate(&tc, &modified).unwrap_err();
        assert!(error.contains(id), "{error}");
        eprintln!("{id} {change} rejected: {error}");
        let Outcome::Paths {
            code,
            extra,
            relation,
        } = &mut modified[1].llvm_to_machine[k].outcome
        else {
            unreachable!()
        };
        let rebuilt = check(
            code,
            words(&release.llvm_instances[k], &release.mir_to_llvm),
            extra.as_deref(),
        );
        if matches!(change, "change cursor" | "omit target" | "redirect resume") {
            assert!(rebuilt.is_err());
        } else {
            **relation = rebuilt.unwrap();
            assert_ne!(relation.machine, relation.llvm);
            let err = replay_rust_m2_antt_certificate(&tc, &modified).unwrap_err();
            assert!(err.contains("dual-kernel AnTT certificate failed"), "{err}");
            eprintln!("{id} {change} failed regenerated machine equality");
        }
    }
}
