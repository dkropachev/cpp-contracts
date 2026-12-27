"""Production-shaped event extraction, byte mutations and kernel counterexamples."""

from copy import deepcopy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.event_machine import Address, decode
from cpp_contracts.rust_frontend.event_memory import fence, rmw
from cpp_contracts.rust_frontend.event_object import landing_pads, observe
from cpp_contracts.rust_frontend.event_paths import Paths, drop_glue, frame_mapping
from cpp_contracts.verification import events, trace, transfer
from tests.test_rust_integers import make_workspace
from tests.test_rust_source_proofs import TOOLS

SOURCE = """use std::sync::atomic::{fence, AtomicU64, Ordering};

pub fn claim(word: &AtomicU64, mask: u64) -> u64 {
    word.fetch_or(mask, Ordering::Acquire)
}

pub fn clear(word: &AtomicU64, mask: u64) -> u64 {
    word.fetch_and(mask, Ordering::Release)
}

pub fn order() { fence(Ordering::SeqCst) }

pub async fn wait(input: String) -> String {
    std::future::ready(input).await
}

pub fn make(input: String) -> std::pin::Pin<Box<dyn std::future::Future<Output=String>>> {
    Box::pin(wait(input))
}
"""
NAMES = dict(claim="claim", clear="clear", fence="std::sync::atomic::fence",
             fetch_or="std::sync::atomic::Atomic::<u64>::fetch_or",
             fetch_and="std::sync::atomic::Atomic::<u64>::fetch_and",
             poll="wait::{closure#0}", cancel=drop_glue("{async fn body of wait()}"))


def cases():
    # Independent paths to exercise path laws even when the production
    # consumer is not checked out. Object extraction is tested separately.
    def pair(left, right=None):
        return [dict(events=text.split()) for text in (left, right or left)]

    endings = dict(success="release dispose", failed="release dispose error", pending="restore",
                   panicked="destroy dispose")
    tags = dict(success=1, failed=1, pending=3, panicked=2)
    return dict(
        claim=dict(operation="or"), clear=dict(operation="and"),
        orders=[dict(first_fence="left", left_observes=False, right_observes=True, first_lock="register")],
        sc=dict(install=True, shutdown=True), resume=3,
        cancel=[["request"], [], [], ["capacity"], ["dispose", "destroy"], ["dispose", "destroy"]],
        poll=[{k: dict(events=(prefix + "poll take check " + end).split(), tag=tags[k]) for k, end in endings.items()}
              for prefix in ("submit ", "")],
        register=pair("slot lock clone unlock", "slot lock replace unlock"),
        receive=pair("slot lock extract unlock"),
        install=pair("claim slot lock fence observe unlock"),
        resolve=pair("lock extract unlock", "lock extract unlock wake"),
        shutdown=pair("close fence scan lock extract unlock", "close fence scan lock extract unlock wake"),
        abandon=pair("slot lock discard insert unlock notify"),
        discard=pair("slot lock discard unlock clear"),
        retire=dict(events="lock extract remove unlock clear".split()),
        orphanShutdown=dict(events="close fence scan lock unlock".split()),
        lateReply=pair("lock extract unlock"),
        lateShutdown=pair("close fence scan lock unlock"),
    )


class EventObjects(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        root = Path(directory.name)
        manifest = make_workspace(root)
        (root/"src/lib.rs").write_text(SOURCE)
        with patch.dict(os.environ, CARGO_PROFILE_DEV_DEBUG="0"):
            cls.bundle = extract_rust_shared_input(manifest, package="machine_widths", target_dir=root/"target",
                                                    include_uncontracted=True, codegen=True, event_instances=True)
        cls.records = observe(cls.bundle, root/"target", NAMES)
        cls.frame, = [f for u in cls.bundle["profiles"][0]["units"] for f in u["source_receipt"]["coroutines"]
                      if f["def_path"] == NAMES["poll"]]

    def test_live_cancellation_and_spent_frame(self):
        paths = Paths(self.records)
        layout = frame_mapping(self.frame, self.records["poll"], self.records["cancel"])
        stored = layout["mapping"][3]
        frame = Address("frame")
        expected = [[(drop_glue("std::string::String"), frame)], [], [],
                    [(drop_glue(stored["pin"]["type"]), frame + stored["offset"])]]
        for variant, wanted in enumerate(expected):
            m = paths.machine("cancel", rdi=frame)
            m.put(frame + layout["tag"], variant, 1)
            calls = []
            m.run(lambda m, f, arg: calls.append((f, arg("rdi"))))
            self.assertEqual(calls, wanted)

    def test_unknown_layout_or_boundary(self):
        poll = deepcopy(self.records["poll"])
        poll["frame"]["tag_bytes"] = 4
        with self.assertRaisesRegex(ValueError, "direct-tag"):
            frame_mapping(self.frame, poll, self.records["cancel"])
        record = deepcopy(self.records["fence"])
        record["jump"][4] += 1
        with self.assertRaisesRegex(ValueError, "invalid indirect"):
            decode(record)
        with self.assertRaisesRegex(ValueError, "truncated"):
            landing_pads(bytes.fromhex("ffff0104000102"))

    def test_retry_and_real_barrier(self):
        paths = Paths(self.records)
        site = fence(paths.machine, 4)
        self.assertEqual(paths.code["fence"][site].mnemonic, "barrier")
        for role, op, order in (("claim", "or", 2), ("clear", "and", 1)):
            evidence = rmw(paths.machine, role, op, order)
            self.assertLess(evidence["header"], evidence["cas"])
            self.assertLess(evidence["cas"], evidence["retry"])
            record = deepcopy(self.records["fetch_" + op])
            text = bytearray.fromhex(record["text"])
            text[evidence["cas"]] = 0x90
            record["text"] = text.hex()
            with self.assertRaises(ValueError):
                decode(record)

    def test_fence_dispatch_to_acquire(self):
        rows = deepcopy(self.records)
        rows["fence"]["jump"][4] = rows["fence"]["jump"][2]
        with self.assertRaises(ValueError):
            fence(Paths(rows).machine, 4)

    def test_wrong_cas_mask(self):
        paths = Paths(self.records)
        cas = rmw(paths.machine, "claim", "or", 2)["cas"]
        # Turn the update of RDX from OR to AND, preserving instruction length.
        before, = [i for i in paths.code["fetch_or"].values() if i.next_offset == cas]
        self.assertEqual(before.mnemonic, "or")
        rows = deepcopy(self.records)
        text = bytearray.fromhex(rows["fetch_or"]["text"])
        text[before.offset+1] ^= 0x28
        rows["fetch_or"]["text"] = text.hex()
        with self.assertRaisesRegex(ValueError, "CAS location"):
            rmw(Paths(rows).machine, "claim", "or", 2)


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class EventLaws(unittest.TestCase):
    def check(self, facts):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/"spec.json").write_text(json.dumps(facts))
            report = dict(kernels={})
            transfer.check_certificate(report, root, TOOLS, "checked", events.certificate(facts, "checked"),
                                       project="events", modules=events.MODULES)
            self.assertEqual(set(report["kernels"]), {"new", "proved"})

    def test_typed_traces(self):
        self.check(cases())

    def test_invalid_observations_reach_the_kernel_frontend(self):
        forbidden, state, missing, lost, consumed = (cases() for _ in range(5))
        forbidden["orders"].append(dict(first_fence="right", left_observes=False,
                                         right_observes=False, first_lock=None))
        state["poll"][1]["pending"]["tag"] = 1
        missing["cancel"][4].pop()
        lost["shutdown"][1]["events"].pop()
        consumed["poll"][0]["panicked"]["events"].append("destroy")
        for case in (forbidden, state, missing, lost, consumed):
            with self.assertRaises(trace.TransferFailure) as caught:
                self.check(case)
            self.assertEqual(caught.exception.stage, "elaboration")
