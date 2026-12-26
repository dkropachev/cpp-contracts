"""A small source adapter for a repeatedly invoked Rust Boolean poll step."""

import json
from pathlib import Path

from .extract import extract_rust_shared_input
from .refinement import make_obligations, rust_source
from ..verification.check import file_hash
from ..verification.transfer import verify_transfer


def _branches(unit):
    """Interpret the supported scalar MIR fragment for both possible inputs."""
    boolean = {"kind": "bool", "bits": 1, "signed": False}
    parameter, = unit["parameters"]
    body = unit["body"]
    if (unit["extraction_status"] != "extracted" or unit["closure_status"] != "extracted"
            or unit["dependencies"] or unit["assumptions"] or parameter["type"] != boolean
            or unit["result_type"] != boolean or body["op"] != "scope"
            or unit["source_receipt"]["mutable_parameters"]):
        raise ValueError("expected a pure Boolean poll step")
    branch, = body["statements"]
    if (branch["op"] != "if" or branch["condition"]["op"] != "parameter"
            or branch["condition"]["parameter"] != parameter["id"]):
        raise ValueError("expected a branch on the input")
    for bit in (False, True):
        arm = branch["then" if bit else "else"]
        if (arm["op"] != "return" or arm["value"]["op"] != "literal"
                or type(arm["value"]["value"]) is not bool):
            raise ValueError("expected an immediate Boolean return")
        yield bit, arm["value"]["value"]


def derive_boolean_poll(manifest, *, package, definition, driver_binary=None):
    """Extract a fresh compiler-selected body. No user-supplied proof or graph."""
    bundle = extract_rust_shared_input(manifest, package=package, driver_binary=driver_binary)
    unit, = [u for u in bundle["profiles"][0]["units"] if u["qualified_name"] == definition]
    source = rust_source(bundle, unit)
    edges = {}
    for bit, result in _branches(unit):
        event = "set" if bit else "clear"
        entry = "read-" + event
        edges[event] = {"from": "live", "to": entry, "event": event, "operation": "input"}
        edges["evaluate-" + event] = {
            "from": entry, "to": "positive" if result else "negative", "event": None, "operation": "branch"}
    edges["pending"] = {"from": "negative", "to": "live", "event": "pending", "operation": "return"}
    edges["ready"] = {"from": "positive", "to": "done", "event": "ready", "operation": "return"}
    alpha = {"live": "live", "read-clear": "unset", "negative": "unset",
             "read-set": "set", "positive": "set", "done": "done"}
    concrete = dict(states=list(alpha), initial="live", terminal={"done": "true"},
                    transitions=edges, fairness={"input-ready": ["set"]})
    abstract = dict(states=["live", "unset", "set", "done"], initial="live", terminal={"done": "true"},
                    transitions={
                        "set": {"from": "live", "to": "set", "event": "set"},
                        "clear": {"from": "live", "to": "unset", "event": "clear"},
                        "pending": {"from": "unset", "to": "live", "event": "pending"},
                        "ready": {"from": "set", "to": "done", "event": "ready"},
                    }, fairness={"observed-set": ["set"]})
    premises = {"input-ready": {
        "owner": "environment",
        "statement": "Call until true. Every infinite input sequence supplies true infinitely often.",
    }}
    operations = {
        "input": {"owner": "environment", "binding": "input-ready"},
        "branch": {"owner": "driver", "binding": "poll"},
        "return": {"owner": "driver", "binding": "poll"},
    }
    claims = {"complete": dict(kind="progress", trigger=["live"], outcome=["done"],
                               allowed_premises=list(premises))}
    return dict(sources={"poll": source}, concrete=concrete, abstract=abstract, abstraction=alpha,
                operations=operations, claims=claims, premises=premises,
                tools={"adapter": file_hash(__file__), "rustc-driver": source["compiler"]["driver_sha256"]})


def verify_boolean_poll(manifest, toolchain_lock, output, tools, *, package, definition, driver_binary=None):
    """Issue a source verdict only through this fixed, independently extracted adapter."""
    def derive():
        return derive_boolean_poll(manifest, package=package, definition=definition, driver_binary=driver_binary)

    plan = make_obligations(**derive())
    report = verify_transfer(plan, toolchain_lock, output, tools, derive=derive)
    if report["passed"]:
        report.update(guarantee_level="conditional-source", source_correspondence="checked",
                      scope="Repeated pure Boolean calls through the first true result")
        (Path(output) / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
