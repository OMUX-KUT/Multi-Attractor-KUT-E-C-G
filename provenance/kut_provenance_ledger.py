#!/usr/bin/env python3
"""
Unified 2-Tier RFC 6962 Provenance Store across Physics, Math, and AI Agent experiments.
Stdlib-only. Genesis Entry #0 anchored at KUT-OrientedSSG v2.1 (commit 0867a21).
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Dict, List
import zipfile

GENESIS_ORIENTED_SSG_V3_ROOT = "059bba3b4c93a5772b35eefab318c5387116d1580f1f505da41e27ff90808052"
GENESIS_MAIN_TEX_SHA256      = "61d36e5e7bef21c3864ffd2c96172c09227a1bfb4e6c2c2b127f371a1fab5c35"
GENESIS_GIT_COMMIT           = "0867a21"
GENESIS_GIT_TAG              = "v2.1.0-oriented-ssg"
ZERO_HASH64                  = "0" * 64


def rfc6962_leaf(data: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + data).digest()


def rfc6962_node(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def rfc6962_root_from_leaves(leaf_hashes: List[bytes]) -> str:
    if not leaf_hashes:
        return hashlib.sha256(b"").hexdigest()
    if len(leaf_hashes) == 1:
        return leaf_hashes[0].hex()
    k = 1
    while k * 2 < len(leaf_hashes):
        k *= 2
    left = bytes.fromhex(rfc6962_root_from_leaves(leaf_hashes[:k]))
    right = bytes.fromhex(rfc6962_root_from_leaves(leaf_hashes[k:]))
    return rfc6962_node(left, right).hex()


def canonical_entry_bytes(entry_payload: Dict[str, object]) -> bytes:
    return json.dumps(entry_payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def verify_experiment_zip(zip_path: Path, meta_filename: str) -> Dict[str, object]:
    with zipfile.ZipFile(zip_path, "r") as zf:
        meta = json.loads(zf.read(meta_filename))
        leaf_hashes = []
        for leaf in meta["leaves"]:
            raw = zf.read(leaf["file"])
            if "sha256" in leaf:
                actual_sha = hashlib.sha256(raw).hexdigest()
                assert actual_sha == leaf["sha256"], f"Leaf SHA-256 mismatch: {leaf['file']}"
            leaf_hashes.append(rfc6962_leaf(raw))
        recomputed = rfc6962_root_from_leaves(leaf_hashes)
        assert recomputed == meta["rfc6962_merkle_root"], (
            f"Tier-1 Merkle mismatch: {recomputed} != {meta['rfc6962_merkle_root']}"
        )
        return {"bundle_root": recomputed, "n_leaves": len(leaf_hashes)}


def init_genesis_ledger(ledger_path: Path, genesis_zip: Path | None = None) -> Dict[str, object]:
    n_leaves = 25
    if genesis_zip is not None and genesis_zip.exists():
        t1 = verify_experiment_zip(genesis_zip, "rfc6962_merkle_bundle_v3.json")
        assert t1["bundle_root"] == GENESIS_ORIENTED_SSG_V3_ROOT, "Genesis ZIP root mismatch!"
        n_leaves = int(t1["n_leaves"])

    payload = {
        "seq_id": 0,
        "domain": "quantum_magnetism_formal_verification",
        "experiment_id": "KUT-OrientedSSG-v2.1",
        "bundle_merkle_root": GENESIS_ORIENTED_SSG_V3_ROOT,
        "n_bundle_leaves": n_leaves,
        "manuscript_sha256": GENESIS_MAIN_TEX_SHA256,
        "zero_sorry_verified": True,
        "prev_entry_leaf_hash": ZERO_HASH64,
        "git_commit": GENESIS_GIT_COMMIT,
        "git_tag": GENESIS_GIT_TAG,
        "timestamp_utc": "2026-12-02T08:10:00Z",
    }
    entry_leaf = rfc6962_leaf(canonical_entry_bytes(payload)).hex()
    ledger = {
        "schema": "KUT-RFC6962-Provenance-Store-v1",
        "tree_size": 1,
        "ledger_merkle_root": entry_leaf,
        "entries": [{"payload": payload, "entry_rfc6962_leaf": entry_leaf}],
    }
    ledger_path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return ledger


def append_verified_experiment(
    ledger_path: Path,
    domain: str,
    experiment_id: str,
    zip_path: Path,
    meta_filename: str,
    zero_sorry_verified: bool,
    git_commit: str = "",
    git_tag: str = "",
) -> Dict[str, object]:
    if not zero_sorry_verified:
        raise ValueError("ADMISSION DENIED: zero_sorry_verified is False.")

    t1 = verify_experiment_zip(zip_path, meta_filename)
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    entries = ledger["entries"]
    prev_hash = entries[-1]["entry_rfc6962_leaf"]

    payload = {
        "seq_id": len(entries),
        "domain": domain,
        "experiment_id": experiment_id,
        "bundle_merkle_root": t1["bundle_root"],
        "n_bundle_leaves": t1["n_leaves"],
        "zero_sorry_verified": True,
        "prev_entry_leaf_hash": prev_hash,
        "git_commit": git_commit,
        "git_tag": git_tag,
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    new_leaf = rfc6962_leaf(canonical_entry_bytes(payload)).hex()
    entries.append({"payload": payload, "entry_rfc6962_leaf": new_leaf})
    all_leaves = [bytes.fromhex(e["entry_rfc6962_leaf"]) for e in entries]
    ledger["tree_size"] = len(entries)
    ledger["ledger_merkle_root"] = rfc6962_root_from_leaves(all_leaves)
    ledger_path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return ledger


def verify_ledger_chain(ledger_path: Path, genesis_zip: Path | None = None) -> str:
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    entries = ledger["entries"]
    assert len(entries) == ledger["tree_size"] and len(entries) >= 1, "Invalid ledger size"
    assert entries[0]["payload"]["bundle_merkle_root"] == GENESIS_ORIENTED_SSG_V3_ROOT, "Genesis root tampered!"
    assert entries[0]["payload"]["git_commit"] == GENESIS_GIT_COMMIT, "Genesis commit tampered!"

    if genesis_zip is not None and genesis_zip.exists():
        t1 = verify_experiment_zip(genesis_zip, "rfc6962_merkle_bundle_v3.json")
        assert t1["bundle_root"] == GENESIS_ORIENTED_SSG_V3_ROOT, "Genesis ZIP mismatch!"

    leaf_hashes: List[bytes] = []
    expected_prev = ZERO_HASH64
    for idx, item in enumerate(entries):
        p = item["payload"]
        assert p["seq_id"] == idx, f"Sequence gap at {idx}"
        assert p["zero_sorry_verified"] is True, f"Unverified entry at {idx}"
        assert p["prev_entry_leaf_hash"] == expected_prev, f"Broken hash chain at {idx}"
        lh = rfc6962_leaf(canonical_entry_bytes(p))
        assert lh.hex() == item["entry_rfc6962_leaf"], f"Entry leaf hash mismatch at {idx}"
        leaf_hashes.append(lh)
        expected_prev = lh.hex()

    root = rfc6962_root_from_leaves(leaf_hashes)
    assert root == ledger["ledger_merkle_root"], "Global ledger Merkle root mismatch!"
    return root


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["init", "verify"])
    ap.add_argument("--ledger", default="provenance/kut_provenance_ledger.json")
    ap.add_argument("--genesis-zip", default="kut_oriented_ssg_v2_1/archive/kut_oriented_ssg_colab_verified_bundle_v3_FINAL.zip")
    args = ap.parse_args()
    lp = Path(args.ledger)
    gz = Path(args.genesis_zip) if args.genesis_zip else None
    if args.cmd == "init":
        out = init_genesis_ledger(lp, gz)
        print(f"GENESIS LEDGER INITIALIZED | tree_size={out['tree_size']} | root={out['ledger_merkle_root']}")
    else:
        r = verify_ledger_chain(lp, gz)
        print(f"PROVENANCE LEDGER CHAIN PASS | root={r}")
