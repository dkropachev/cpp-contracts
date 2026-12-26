"""Shard ownership, affinity, messaging, and cross-shard resource transfer model.

This module provides a deterministic shard-ownership policy model and strict
negative-enforcement validators for Issue #11 Deliverable 3 and Acceptance
Criterion 2. It models explicit owner-shard constraints, message queues, and
cross-shard resource transfer transitions; it does NOT substitute axioms for
C++ function bodies or claim Seastar runtime/allocator proofs.
"""

from dataclasses import dataclass

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

SHARD_VIOLATION_KINDS = frozenset({
    "wrong-shard-access",
    "wrong-resource-shard",
    "missing-ownership-transfer",
    "broken-transfer",
    "in-transit-access",
    "duplicate-queue",
    "wrong-destination-receive",
    "use-after-release",
    "double-release",
})


class ShardAccessViolation(IRError):
    """Raised when a shard-affinity or cross-shard transfer constraint fails."""

    def __init__(self, kind, message, *, details=None):
        if kind not in SHARD_VIOLATION_KINDS:
            raise IRError("unknown shard violation kind: " + str(kind))
        super().__init__(message)
        self.kind = kind
        self.details = dict(details or {})


def _validate_shard(value, label="shard"):
    if type(value) is not int or value < 0:
        raise IRError(label + " must be a non-negative integer")
    return value


def _validate_id(value, label="identifier"):
    if type(value) is not str or not value.strip():
        raise IRError(label + " must be a nonempty string")
    return value


@dataclass
class ResourceOwnership:
    """Single-owner resource state across shards (owned, in-transit, released)."""

    resource_id: str
    owner_shard: int
    state: str = "owned"  # owned | in-transit | released
    destination_shard: int | None = None
    cleanups: int = 0

    def to_dict(self):
        return {
            "resource_id": self.resource_id,
            "owner_shard": self.owner_shard,
            "state": self.state,
            "destination_shard": self.destination_shard,
            "cleanups": self.cleanups,
        }


@dataclass
class MessageSlot:
    """One cross-shard message slot tracking transfer ownership."""

    slot_id: str
    owner_shard: int
    destination_shard: int
    status: str = "idle"  # idle | queued | delivered | cancelled
    resource_id: str | None = None
    transfer_declared: bool = False

    def to_dict(self):
        return {
            "slot_id": self.slot_id,
            "owner_shard": self.owner_shard,
            "destination_shard": self.destination_shard,
            "status": self.status,
            "resource_id": self.resource_id,
            "transfer_declared": self.transfer_declared,
        }


class ShardModel:
    """Explicit shared-nothing shard affinity and cross-shard transfer tracker.

    Every invalid access or cross-shard transfer records a structured violation
    witness and raises ``ShardAccessViolation``. The model always carries
    ``proof_status = "unproved"`` because model-level policy checks do not
    substitute for checked C++/MIR correspondence on Seastar internals.
    """

    def __init__(self):
        self.resources: dict[str, ResourceOwnership] = {}
        self.slots: dict[str, MessageSlot] = {}
        self.events: list[dict] = []
        self.violations: list[dict] = []

    def _fail(self, kind, message, **details):
        record = {"kind": kind, "message": message, "details": details}
        self.violations.append(record)
        raise ShardAccessViolation(kind, message, details=details)

    def allocate_resource(self, resource_id, owner_shard):
        _validate_id(resource_id, "resource_id")
        _validate_shard(owner_shard, "owner_shard")
        if resource_id in self.resources:
            raise IRError("duplicate resource_id in shard model: " + resource_id)
        item = ResourceOwnership(resource_id=resource_id, owner_shard=owner_shard)
        self.resources[resource_id] = item
        self.events.append({
            "event": "allocate-resource",
            "resource_id": resource_id,
            "owner_shard": owner_shard,
        })
        return item

    def require_owner(self, active_shard, owner_shard, *, subject="state"):
        _validate_shard(active_shard, "active_shard")
        _validate_shard(owner_shard, "owner_shard")
        if active_shard != owner_shard:
            self._fail(
                "wrong-shard-access",
                f"{subject} owned by shard {owner_shard} accessed from shard {active_shard}",
                active_shard=active_shard,
                owner_shard=owner_shard,
                subject=subject,
            )

    def access_resource(self, active_shard, resource_id):
        _validate_shard(active_shard, "active_shard")
        _validate_id(resource_id, "resource_id")
        item = self.resources.get(resource_id)
        if item is None:
            raise IRError("unknown resource_id: " + resource_id)
        if item.state == "released":
            self._fail(
                "use-after-release",
                f"resource {resource_id!r} accessed after release on shard {active_shard}",
                active_shard=active_shard,
                resource_id=resource_id,
            )
        if item.state == "in-transit":
            self._fail(
                "in-transit-access",
                f"resource {resource_id!r} accessed while in transit to shard {item.destination_shard}",
                active_shard=active_shard,
                resource_id=resource_id,
                destination_shard=item.destination_shard,
            )
        if item.owner_shard != active_shard:
            self._fail(
                "wrong-resource-shard",
                f"resource {resource_id!r} owned by shard {item.owner_shard} accessed from shard {active_shard}",
                active_shard=active_shard,
                owner_shard=item.owner_shard,
                resource_id=resource_id,
            )
        self.events.append({
            "event": "access-resource",
            "resource_id": resource_id,
            "active_shard": active_shard,
        })
        return item

    def release_resource(self, active_shard, resource_id):
        _validate_shard(active_shard, "active_shard")
        _validate_id(resource_id, "resource_id")
        item = self.resources.get(resource_id)
        if item is None:
            raise IRError("unknown resource_id: " + resource_id)
        if item.state == "released":
            self._fail(
                "double-release",
                f"resource {resource_id!r} released more than once",
                active_shard=active_shard,
                resource_id=resource_id,
            )
        if item.state == "in-transit":
            self._fail(
                "in-transit-access",
                f"resource {resource_id!r} released while in transit to shard {item.destination_shard}",
                active_shard=active_shard,
                resource_id=resource_id,
                destination_shard=item.destination_shard,
            )
        if item.owner_shard != active_shard:
            self._fail(
                "wrong-resource-shard",
                f"resource {resource_id!r} owned by shard {item.owner_shard} released from shard {active_shard}",
                active_shard=active_shard,
                owner_shard=item.owner_shard,
                resource_id=resource_id,
            )
        item.state = "released"
        item.cleanups += 1
        self.events.append({
            "event": "release-resource",
            "resource_id": resource_id,
            "active_shard": active_shard,
            "cleanups": item.cleanups,
        })
        return item

    def enqueue_message(
        self,
        slot_id,
        active_shard,
        owner_shard,
        destination_shard,
        *,
        resource_id=None,
        transfer=False,
        omit_ownership_update=False,
    ):
        """Queue a message to ``destination_shard``.

        If ``omit_ownership_update=True`` is used to model a deliberately broken
        sender (mirroring ``async_fixture::broken_send``), the slot is queued
        without transferring resource ownership so the subsequent ``receive``
        must catch the ``broken-transfer`` violation.
        """
        _validate_id(slot_id, "slot_id")
        _validate_shard(active_shard, "active_shard")
        _validate_shard(owner_shard, "owner_shard")
        _validate_shard(destination_shard, "destination_shard")
        if type(transfer) is not bool or type(omit_ownership_update) is not bool:
            raise IRError("transfer and omit_ownership_update must be booleans")
        if not omit_ownership_update:
            self.require_owner(active_shard, owner_shard, subject="message slot " + slot_id)
        existing = self.slots.get(slot_id)
        if existing is not None and existing.status == "queued":
            self._fail(
                "duplicate-queue",
                f"message slot {slot_id!r} is already queued",
                slot_id=slot_id,
                active_shard=active_shard,
            )
        if resource_id is not None:
            _validate_id(resource_id, "resource_id")
            item = self.resources.get(resource_id)
            if item is None:
                raise IRError("unknown resource_id: " + resource_id)
            if item.state == "released":
                self._fail(
                    "use-after-release",
                    f"released resource {resource_id!r} attached to message slot {slot_id!r}",
                    slot_id=slot_id,
                    resource_id=resource_id,
                )
            if item.state == "in-transit":
                self._fail(
                    "in-transit-access",
                    f"resource {resource_id!r} already in transit when queuing slot {slot_id!r}",
                    slot_id=slot_id,
                    resource_id=resource_id,
                )
            if not omit_ownership_update:
                if item.owner_shard != active_shard:
                    self._fail(
                        "wrong-resource-shard",
                        f"resource {resource_id!r} owned by shard {item.owner_shard} sent from shard {active_shard}",
                        active_shard=active_shard,
                        owner_shard=item.owner_shard,
                        resource_id=resource_id,
                    )
                if item.owner_shard != destination_shard and not transfer:
                    self._fail(
                        "missing-ownership-transfer",
                        f"cross-shard send of live resource {resource_id!r} to shard {destination_shard} without transfer",
                        active_shard=active_shard,
                        owner_shard=item.owner_shard,
                        destination_shard=destination_shard,
                        resource_id=resource_id,
                    )
                if transfer:
                    item.state = "in-transit"
                    item.destination_shard = destination_shard
        slot = MessageSlot(
            slot_id=slot_id,
            owner_shard=owner_shard,
            destination_shard=destination_shard,
            status="queued",
            resource_id=resource_id,
            transfer_declared=transfer and not omit_ownership_update,
        )
        self.slots[slot_id] = slot
        self.events.append({
            "event": "enqueue-message",
            "slot_id": slot_id,
            "active_shard": active_shard,
            "destination_shard": destination_shard,
            "resource_id": resource_id,
            "transfer_declared": slot.transfer_declared,
        })
        return slot

    def receive_message(self, slot_id, active_shard):
        _validate_id(slot_id, "slot_id")
        _validate_shard(active_shard, "active_shard")
        slot = self.slots.get(slot_id)
        if slot is None or slot.status != "queued" or slot.destination_shard != active_shard:
            self._fail(
                "wrong-destination-receive",
                f"message slot {slot_id!r} cannot be received on shard {active_shard}",
                slot_id=slot_id,
                active_shard=active_shard,
                expected_destination=None if slot is None else slot.destination_shard,
                slot_status=None if slot is None else slot.status,
            )
        if slot.resource_id is not None:
            item = self.resources[slot.resource_id]
            if item.state == "released":
                self._fail(
                    "use-after-release",
                    f"message slot {slot_id!r} delivered released resource {slot.resource_id!r}",
                    slot_id=slot_id,
                    resource_id=slot.resource_id,
                )
            if item.state == "in-transit":
                if item.destination_shard != active_shard:
                    self._fail(
                        "broken-transfer",
                        f"resource {slot.resource_id!r} in transit to shard {item.destination_shard}, not {active_shard}",
                        slot_id=slot_id,
                        active_shard=active_shard,
                        destination_shard=item.destination_shard,
                        resource_id=slot.resource_id,
                    )
                item.owner_shard = active_shard
                item.state = "owned"
                item.destination_shard = None
            elif item.owner_shard != active_shard:
                self._fail(
                    "broken-transfer",
                    f"resource {slot.resource_id!r} arrived on shard {active_shard} while still owned by shard {item.owner_shard}",
                    slot_id=slot_id,
                    active_shard=active_shard,
                    owner_shard=item.owner_shard,
                    resource_id=slot.resource_id,
                )
        slot.owner_shard = active_shard
        slot.status = "delivered"
        self.events.append({
            "event": "receive-message",
            "slot_id": slot_id,
            "active_shard": active_shard,
            "resource_id": slot.resource_id,
        })
        return slot

    def cancel_slot(self, slot_id, active_shard, owner_shard):
        _validate_id(slot_id, "slot_id")
        self.require_owner(active_shard, owner_shard, subject="message slot " + slot_id)
        slot = self.slots.get(slot_id)
        if slot is None:
            raise IRError("unknown message slot: " + slot_id)
        if slot.resource_id is not None:
            item = self.resources[slot.resource_id]
            if item.state == "in-transit" and slot.owner_shard == active_shard:
                item.state = "owned"
                item.destination_shard = None
            if item.state == "owned":
                self.release_resource(active_shard, slot.resource_id)
        slot.status = "cancelled"
        self.events.append({
            "event": "cancel-slot",
            "slot_id": slot_id,
            "active_shard": active_shard,
        })
        return slot

    def snapshot(self):
        payload = {
            "kind": "async-shard-policy-trace",
            "schema_version": 1,
            "proof_status": "unproved",
            "scope": "explicit-shard-ownership-policy-model; not a Seastar runtime proof",
            "resources": {key: value.to_dict() for key, value in sorted(self.resources.items())},
            "slots": {key: value.to_dict() for key, value in sorted(self.slots.items())},
            "events": list(self.events),
            "violations": list(self.violations),
        }
        return {**payload, "fingerprint": digest(payload)}


def enforce_shard_transfer_soundness(report, *, shard_error_targets):
    """Enforce Issue #11 Acceptance Criterion 2 on a verification or suite report.

    ``shard_error_targets`` maps canonical target IDs (or ``(profile_id, target_id)``
    pairs) that contain shard-ownership or cross-shard-transfer errors to their
    violation kind (from ``SHARD_VIOLATION_KINDS``).

    Raises ``IRError`` if any such target receives an unconditional ``proved``
    (or ``conditional``) outcome, if a ``violated`` claim lacks checked
    counterevidence, or if any dependency was treated as an axiom.
    """
    if not isinstance(report, dict) or not isinstance(report.get("profiles"), list):
        raise IRError("verification report must be a dict with profiles")
    if not isinstance(shard_error_targets, dict) or not shard_error_targets:
        raise IRError("shard_error_targets must map negative target identities to violation kinds")
    normalized = {}
    for key, kind in shard_error_targets.items():
        if kind not in SHARD_VIOLATION_KINDS:
            raise IRError("unknown shard error classification: " + str(kind))
        if isinstance(key, str) and key:
            normalized[(None, key)] = kind
        elif (
            isinstance(key, (tuple, list))
            and len(key) == 2
            and all(isinstance(part, str) and part for part in key)
        ):
            normalized[(key[0], key[1])] = kind
        else:
            raise IRError("invalid shard error target key")

    checked_entries = []
    for profile in report["profiles"]:
        profile_id = profile.get("id")
        for function in profile.get("functions", []):
            target_id = function.get("target_id") or function.get("id")
            violation_kind = normalized.get((profile_id, target_id), normalized.get((None, target_id)))
            if violation_kind is None:
                continue
            outcome = function.get("outcome")
            if outcome in {"proved", "conditional"}:
                raise IRError(
                    f"shard/transfer error target {target_id} ({violation_kind}) "
                    f"cannot receive outcome {outcome!r}"
                )
            if outcome == "violated":
                counterevidence = function.get("counterevidence")
                if not isinstance(counterevidence, dict) or counterevidence.get("status") != "checked":
                    raise IRError(
                        f"violated shard/transfer error target {target_id} requires checked counterevidence"
                    )
            dependencies = function.get("dependencies", [])
            if any(isinstance(dep, dict) and dep.get("used_as_axiom") is True for dep in dependencies):
                raise IRError("shard/transfer check cannot rely on an axiom dependency")
            checked_entries.append({
                "profile_id": profile_id,
                "target_id": target_id,
                "violation_kind": violation_kind,
                "outcome": outcome,
            })
    if not checked_entries:
        raise IRError("none of the declared shard/transfer error targets appeared in the report")
    return {
        "kind": "shard-transfer-soundness-audit",
        "schema_version": 1,
        "enforced": True,
        "proof_status": "unproved",
        "targets": checked_entries,
    }


def audit_shard_violations(
    candidate_outcome,
    *,
    shard_model=None,
    shard_error_kind=None,
    counterevidence=None,
):
    """Audit shard ownership/transfer state and refuse unconditional ``proved``.

    When ``shard_model`` recorded any violations or ``shard_error_kind`` marks a
    known shard/transfer defect, any ``proved`` or ``conditional`` candidate
    outcome is downgraded to ``violated`` (only with checked counterevidence)
    or ``unproved``, accompanied by explicit diagnostics.
    """
    if shard_model is not None and not isinstance(shard_model, ShardModel):
        raise IRError("shard_model must be a ShardModel instance")
    if shard_error_kind is not None and shard_error_kind not in SHARD_VIOLATION_KINDS:
        raise IRError("unknown shard error classification: " + str(shard_error_kind))
    violations = []
    model_snapshot = None
    if shard_model is not None:
        model_snapshot = shard_model.snapshot()
        violations.extend(model_snapshot["violations"])
    if shard_error_kind is not None and not any(v.get("kind") == shard_error_kind for v in violations):
        violations.append({
            "kind": shard_error_kind,
            "message": f"declared shard/transfer error classification: {shard_error_kind}",
            "details": {"source": "declared-target-classification"},
        })

    has_violations = bool(violations)
    effective_outcome = candidate_outcome
    downgraded_from = None
    diagnostics = []
    if has_violations:
        has_checked_counterevidence = (
            isinstance(counterevidence, dict) and counterevidence.get("status") == "checked"
        )
        if candidate_outcome in {"proved", "conditional"}:
            downgraded_from = candidate_outcome
            effective_outcome = "violated" if has_checked_counterevidence else "unproved"
            diagnostics.append({
                "code": "shard-violation-refused-proved",
                "message": (
                    f"refused {candidate_outcome!r} due to shard ownership/transfer violation(s): "
                    + ", ".join(sorted({v["kind"] for v in violations}))
                ),
                "downgraded_to": effective_outcome,
            })
        elif candidate_outcome == "violated" and not has_checked_counterevidence:
            downgraded_from = "violated"
            effective_outcome = "unproved"
            diagnostics.append({
                "code": "shard-violation-unchecked-counterevidence",
                "message": "downgraded unchecked 'violated' outcome to 'unproved'",
                "downgraded_to": "unproved",
            })
        elif candidate_outcome is None:
            effective_outcome = "violated" if has_checked_counterevidence else "unproved"
        for violation in violations:
            diagnostics.append({
                "code": "shard-" + violation["kind"],
                "message": violation["message"],
                "details": violation.get("details", {}),
            })
    return {
        "has_violations": has_violations,
        "violation_kinds": sorted({v["kind"] for v in violations}),
        "violations": violations,
        "effective_outcome": effective_outcome,
        "downgraded_from": downgraded_from,
        "diagnostics": diagnostics,
        "model_snapshot": model_snapshot,
    }


__all__ = [
    "MessageSlot",
    "ResourceOwnership",
    "SHARD_VIOLATION_KINDS",
    "ShardAccessViolation",
    "ShardModel",
    "audit_shard_violations",
    "enforce_shard_transfer_soundness",
]
