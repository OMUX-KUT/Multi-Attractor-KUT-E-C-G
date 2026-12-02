#!/usr/bin/env python3
"""Independent RFC 6962 Merkle Tree verifier for KUT-OrientedSSG v2.1 archive."""
import hashlib, json, sys, zipfile
from pathlib import Path

EXPECTED_ROOT = "059bba3b4c93a5772b35eefab318c5387116d1580f1f505da41e27ff90808052"

def rfc6962_root(digests: list[bytes]) -> bytes:
    if not digests:
        return hashlib.sha256(b"").digest()
    if len(digests) == 1:
        return digests[0]
    k = 1
    while k * 2 < len(digests):
        k *= 2
    return hashlib.sha256(
        b"\x01" + rfc6962_root(digests[:k]) + rfc6962_root(digests[k:])
    ).digest()

def verify_bundle(zip_path: Path) -> None:
    with zipfile.ZipFile(zip_path, "r") as zf:
        meta = json.loads(zf.read("rfc6962_merkle_bundle_v3.json"))
        digests = []
        for leaf in meta["leaves"]:
            raw = zf.read(leaf["file"])
            sha_actual = hashlib.sha256(raw).hexdigest()
            assert sha_actual == leaf["sha256"], f"SHA-256 mismatch: {leaf['file']}"
            digests.append(hashlib.sha256(b"\x00" + raw).digest())
        recomputed = rfc6962_root(digests).hex()
        assert recomputed == meta["rfc6962_merkle_root"] == EXPECTED_ROOT, (
            f"Merkle root mismatch: {recomputed} != {EXPECTED_ROOT}"
        )
        print(f"RFC 6962 VERIFICATION PASS | leaves={len(digests)} | root={recomputed}")

if __name__ == "__main__":
    target = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path("archive/kut_oriented_ssg_colab_verified_bundle_v3_FINAL.zip")
    )
    verify_bundle(target)
