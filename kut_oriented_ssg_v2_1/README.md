# KUT-OrientedSSG v2.1

Falsification-driven primary audit of `arXiv:2601.15735v2` (*Phys. Rev. X* 16, 041052), bidirectional PT-veto altermagnet screening (`spglib`/`spinforge`), pure-`Nat` Lean 4.36.0 reflection kernels, and RFC 6962 Merkle v3 provenance.

## Verified Benchmarks (Colab Primary Logs)
- **Lean 4.36.0 Collinear Reflection (`lean/KUT_ConcreteSSG_Reflection.lean`):** `2.1625s` (5.21x speedup vs `Int`), zero-`sorry`, O_h 48 ops x 16 sites full scan PASS.
- **Lean 4.36.0 Non-Collinear Mn3Sn AHE (`lean/KUT_NonCollinear_Mn3Sn.lean`):** `1.0625s`, zero-`sorry`, default `200,000` heartbeats preserved, PASS.
- **Altermagnet PT-Veto Filter (`python/test_altermagnet_benchmark.py`):** `10/10 passed (0.61s)`, optimal plateau `pt_veto_max_symprec in [1e-4, 1e-2] A`.
- **Primary Audit (`arXiv:2601.15735v2`, 277 unique materials):** Composition proxy falsified (`|r_pb| <= 0.0405`); decontaminated `active_4d + active_5d` OSS accuracy `50.00%` vs `79.50%` (Fisher `p = 0.002368`); `active_5d` Stage-2 SOC reversal `37.50%` (OR `6.04`); SDFT+U net `+6` (`+7/-1`) on heavy-d vs `-12` (`+9/-21`) on `3d` & `3d+f`.
- **RFC 6962 Merkle Root v3 (25 leaves, 38,872 B):** `059bba3b4c93a5772b35eefab318c5387116d1580f1f505da41e27ff90808052`

## Independent Verification
```bash
python3 audit/verify_rfc6962_merkle.py archive/kut_oriented_ssg_colab_verified_bundle_v3_FINAL.zip
pytest -v python/test_altermagnet_benchmark.py
lean lean/KUT_ConcreteSSG_Reflection.lean && lean lean/KUT_NonCollinear_Mn3Sn.lean
```
