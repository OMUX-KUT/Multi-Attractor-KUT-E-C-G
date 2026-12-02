from __future__ import annotations
from dataclasses import dataclass
from typing import Optional, Sequence, Tuple
import numpy as np
import pytest
import spglib


@dataclass(frozen=True)
class SpinSite:
    frac_pos: np.ndarray
    spin_vec: np.ndarray
    species: int


@dataclass(frozen=True)
class SymmetryOp:
    rotation: np.ndarray
    translation: np.ndarray


@dataclass
class AuditDecision:
    passed: bool
    reason: str
    matched_symprec: Optional[float]
    veto_symprec: Optional[float]


def _wrap_frac(v: np.ndarray) -> np.ndarray:
    w = np.mod(v, 1.0)
    w[np.isclose(w, 1.0, atol=1e-7)] = 0.0
    return w


def _classify_collinear_action(
    op: SymmetryOp,
    sites: Sequence[SpinSite],
    pos_tol: float,
    spin_tol: float = 1e-3,
) -> Optional[int]:
    sign: Optional[int] = None
    for s in sites:
        mapped = _wrap_frac(op.rotation @ s.frac_pos + op.translation)
        found = None
        for idx, cand in enumerate(sites):
            if cand.species != s.species:
                continue
            d = _wrap_frac(mapped - cand.frac_pos)
            d = np.minimum(d, 1.0 - d)
            if np.linalg.norm(d) <= pos_tol:
                found = idx
                break
        if found is None:
            return None
        v_src, v_dst = s.spin_vec, sites[found].spin_vec
        if np.allclose(v_dst, v_src, atol=spin_tol):
            loc = 1
        elif np.allclose(v_dst, -v_src, atol=spin_tol):
            loc = -1
        else:
            return None
        if sign is None:
            sign = loc
        elif sign != loc:
            return None
    return sign


def evaluate_altermagnet_with_pt_veto(
    cell: Tuple[np.ndarray, np.ndarray, np.ndarray],
    mag_sites: Sequence[SpinSite],
    symprecs: Sequence[float] = (1e-4, 5e-4, 1e-3, 5e-3, 1e-2, 5e-2),
    pt_veto_max_symprec: float = 1e-2,
) -> AuditDecision:
    net_m = np.sum([s.spin_vec for s in mag_sites], axis=0)
    if np.linalg.norm(net_m) > 1e-4:
        return AuditDecision(False, "Gate1_NetMag", None, None)

    best_pass_tol: Optional[float] = None
    for tol in sorted(symprecs):
        sym = spglib.get_symmetry(cell, symprec=tol)
        if sym is None:
            continue
        ops = [
            SymmetryOp(r.astype(float), t.astype(float))
            for r, t in zip(sym["rotations"], sym["translations"])
        ]
        pos_tol = max(1e-3, tol / 2.0)
        flips = [op for op in ops if _classify_collinear_action(op, mag_sites, pos_tol) == -1]
        if not flips:
            continue

        has_t_flip = any(np.allclose(op.rotation, np.eye(3), atol=1e-6) for op in flips)
        has_i_flip = any(np.allclose(op.rotation, -np.eye(3), atol=1e-6) for op in flips)
        has_rot_flip = any(
            (not np.allclose(op.rotation, np.eye(3), atol=1e-6))
            and (not np.allclose(op.rotation, -np.eye(3), atol=1e-6))
            for op in flips
        )

        if (has_t_flip or has_i_flip) and tol <= pt_veto_max_symprec:
            return AuditDecision(False, "Gate3_PT_or_Trans_Veto", None, tol)

        if has_rot_flip and not (has_t_flip or has_i_flip) and best_pass_tol is None:
            best_pass_tol = tol

    if best_pass_tol is not None:
        return AuditDecision(True, "PASS_Altermagnet", best_pass_tol, None)
    return AuditDecision(False, "Gate2_or_3_NoValidAltermagnetOp", None, None)


# --- 結晶生成器 ---

def build_rutile(a: float, c: float, u: float, z_mag: int, z_lig: int, strain_dx: float = 0.0):
    lat = np.diag([a, a, c])
    pos = np.array([
        [0.0 + strain_dx, 0.0, 0.0], [0.5, 0.5, 0.5],
        [u, u, 0.0], [1 - u, 1 - u, 0.0],
        [0.5 + u, 0.5 - u, 0.5], [0.5 - u, 0.5 + u, 0.5],
    ])
    nums = np.array([z_mag, z_mag, z_lig, z_lig, z_lig, z_lig])
    mag = [
        SpinSite(pos[0], np.array([0.0, 0.0, 1.0]), z_mag),
        SpinSite(pos[1], np.array([0.0, 0.0, -1.0]), z_mag),
    ]
    return (lat, pos, nums), mag


def build_nias(a: float, c: float, z_mag: int, z_lig: int):
    lat = np.array([[a, 0.0, 0.0], [-0.5 * a, 0.5 * np.sqrt(3.0) * a, 0.0], [0.0, 0.0, c]])
    pos = np.array([[0.0, 0.0, 0.0], [0.0, 0.0, 0.5], [1/3, 2/3, 0.25], [2/3, 1/3, 0.75]])
    nums = np.array([z_mag, z_mag, z_lig, z_lig])
    mag = [
        SpinSite(pos[0], np.array([0.0, 0.0, 1.0]), z_mag),
        SpinSite(pos[1], np.array([0.0, 0.0, -1.0]), z_mag),
    ]
    return (lat, pos, nums), mag


def build_fesb2_marcasite():
    lat = np.diag([5.83, 6.53, 3.20])
    x, y = 0.188, 0.356
    pos = np.array([
        [0.0, 0.0, 0.0], [0.5, 0.5, 0.5],
        [x, y, 0.0], [1 - x, 1 - y, 0.0],
        [0.5 - x, 0.5 + y, 0.5], [0.5 + x, 0.5 - y, 0.5],
    ])
    nums = np.array([26, 26, 51, 51, 51, 51])
    mag = [
        SpinSite(pos[0], np.array([0.0, 0.0, 1.0]), 26),
        SpinSite(pos[1], np.array([0.0, 0.0, -1.0]), 26),
    ]
    return (lat, pos, nums), mag


def build_pnma_perovskite_cacro3(tilt_scale: float = 1.0):
    """
    直方晶ペロブスカイト Pnma (No. 62) CaCrO3 型 G-AFM（歪み誘起交代磁性体）。
    tilt_scale = 1.0: 実験傾斜構造, tilt_scale -> 0.0: 理想立方晶（並進AFM極限）
    """
    a0 = 3.745
    a = np.sqrt(2.0) * a0 * (1.0 - 0.002 * tilt_scale)
    b = 2.0 * a0
    c = np.sqrt(2.0) * a0 * (1.0 + 0.003 * tilt_scale)
    lat = np.diag([a, b, c])

    # Cr (4b): 反転中心位置、G型AFM (+ - - +)
    cr_pos = np.array([
        [0.0, 0.0, 0.5],
        [0.5, 0.0, 0.0],
        [0.0, 0.5, 0.5],
        [0.5, 0.5, 0.0],
    ])
    cr_spins = [1.0, -1.0, -1.0, 1.0]

    def wyckoff_4c(x, z):
        return np.mod(np.array([
            [x, 0.25, z],
            [0.5 - x, 0.75, z + 0.5],
            [-x, 0.75, -z],
            [x + 0.5, 0.25, 0.5 - z],
        ]), 1.0)

    def wyckoff_8d(x, y, z):
        return np.mod(np.array([
            [x, y, z], [0.5 - x, -y, z + 0.5], [-x, y + 0.5, -z], [x + 0.5, 0.5 - y, 0.5 - z],
            [-x, -y, -z], [x + 0.5, y, 0.5 - z], [x, 0.5 - y, z], [0.5 - x, y + 0.5, z + 0.5],
        ]), 1.0)

    ca_pos = wyckoff_4c(0.032 * tilt_scale, -0.006 * tilt_scale)
    o1_pos = wyckoff_4c(0.5 - 0.013 * tilt_scale, 0.068 * tilt_scale)
    o2_pos = wyckoff_8d(0.25 + 0.035 * tilt_scale, 0.036 * tilt_scale, 0.25 - 0.035 * tilt_scale)

    pos = np.vstack([cr_pos, ca_pos, o1_pos, o2_pos])
    nums = np.array([24]*4 + [20]*4 + [8]*12)
    mag = [SpinSite(cr_pos[i], np.array([0.0, 0.0, cr_spins[i]]), 24) for i in range(4)]
    return (lat, pos, nums), mag


def build_cr2o3_corundum():
    a, alpha = 5.36, np.deg2rad(55.1)
    cx = np.cos(alpha)
    tx, ty, tz = np.sqrt((1 - cx)/2), np.sqrt((1 - cx)/6), np.sqrt((1 + 2*cx)/3)
    lat = a * np.array([[tx, -ty, tz], [0.0, 2*ty, tz], [-tx, -ty, tz]])
    u, x = 0.1525, 0.556
    pos = np.mod(np.array([
        [u, u, u], [0.5-u, 0.5-u, 0.5-u], [0.5+u, 0.5+u, 0.5+u], [-u, -u, -u],
        [x, 0.5-x, 0.25], [0.25, x, 0.5-x], [0.5-x, 0.25, x],
        [-x, 0.5+x, 0.75], [0.75, -x, 0.5+x], [0.5+x, 0.75, -x],
    ]), 1.0)
    nums = np.array([24]*4 + [8]*6)
    mag = [SpinSite(pos[i], np.array([0.0, 0.0, [1, -1, 1, -1][i]]), 24) for i in range(4)]
    return (lat, pos, nums), mag


def build_cumnas_tetragonal(strain_dz: float = 0.0):
    lat = np.diag([3.820, 3.820, 6.318])
    z_mn, z_as = 0.330, 0.734
    pos = np.mod(np.array([
        [0.75, 0.25, 0.0], [0.25, 0.75, 0.0],
        [0.25, 0.25, z_mn + strain_dz], [0.75, 0.75, 1.0 - z_mn],
        [0.25, 0.25, z_as], [0.75, 0.75, 1.0 - z_as],
    ]), 1.0)
    nums = np.array([29, 29, 25, 25, 33, 33])
    mag = [
        SpinSite(pos[2], np.array([1.0, 0.0, 0.0]), 25),
        SpinSite(pos[3], np.array([-1.0, 0.0, 0.0]), 25),
    ]
    return (lat, pos, nums), mag


def build_gtype_cubic_afm():
    lat = np.diag([8.0, 4.0, 4.0])
    pos = np.array([[0.0, 0.0, 0.0], [0.5, 0.0, 0.0]])
    nums = np.array([26, 26])
    mag = [
        SpinSite(pos[0], np.array([0.0, 0.0, 1.0]), 26),
        SpinSite(pos[1], np.array([0.0, 0.0, -1.0]), 26),
    ]
    return (lat, pos, nums), mag


@pytest.mark.parametrize("name,builder", [
    ("RuO2_P42mnm",    lambda: build_rutile(4.492, 3.106, 0.3056, 44, 8)),
    ("MnF2_P42mnm",    lambda: build_rutile(4.873, 3.310, 0.3050, 25, 9)),
    ("MnTe_P63mmc",    lambda: build_nias(4.148, 6.710, 25, 52)),
    ("CrSb_P63mmc",    lambda: build_nias(4.123, 5.470, 24, 51)),
    ("FeSb2_Pnnm",     build_fesb2_marcasite),
    ("CaCrO3_Pnma",    lambda: build_pnma_perovskite_cacro3(tilt_scale=1.0)),
])
def test_known_altermagnets_100pct_recall(name, builder):
    cell, mag = builder()
    res = evaluate_altermagnet_with_pt_veto(cell, mag)
    assert res.passed, f"{name} が誤棄却された: {res}"


@pytest.mark.parametrize("name,builder", [
    ("Cr2O3_R3c_PT",      build_cr2o3_corundum),
    ("CuMnAs_P4nmm_PT",   build_cumnas_tetragonal),
    ("GType_Cubic_Trans", build_gtype_cubic_afm),
])
def test_negative_controls_0pct_false_positive(name, builder):
    cell, mag = builder()
    res = evaluate_altermagnet_with_pt_veto(cell, mag)
    assert not res.passed and res.reason == "Gate3_PT_or_Trans_Veto", f"{name} 偽陽性: {res}"


def test_pnma_zero_tilt_reverts_to_translational_veto():
    cell, mag = build_pnma_perovskite_cacro3(tilt_scale=0.0)
    res = evaluate_altermagnet_with_pt_veto(cell, mag)
    assert not res.passed and res.reason == "Gate3_PT_or_Trans_Veto"
