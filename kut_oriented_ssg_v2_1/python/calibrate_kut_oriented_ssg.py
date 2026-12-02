from __future__ import annotations
import json
from pathlib import Path
from typing import Dict, Tuple
import numpy as np
import pandas as pd
from scipy.stats import pointbiserialr, spearmanr
from sklearn.model_selection import StratifiedKFold

DELTA_E_BASE_MEV = 0.29  # 論文実測: 配向SSA構造間の特徴エネルギー差 (meV/磁性原子)

REQ_MAT_COLS = {"material_id", "orbital_class", "chi_comp", "chi_sdft", "gamma_frust", "rank_inverted"}
REQ_CAND_COLS = {"material_id", "ssa_id", "e1_rel_mev", "is_exp_ground_state"}


def evaluate_proxy_correlation(df_mat: pd.DataFrame, col_proxy: str) -> Tuple[float, float, float]:
    x = df_mat[col_proxy].to_numpy(dtype=float)
    y = df_mat["rank_inverted"].to_numpy(dtype=int)
    if np.std(x) < 1e-12 or np.std(y) < 1e-12:
        return 0.0, 1.0, 0.0
    r_pb, p_pb = pointbiserialr(y, x)
    rho_s, _ = spearmanr(x, y)
    return float(r_pb), float(p_pb), float(rho_s)


def optimize_fixed_top_k(df_cand: pd.DataFrame, df_mat: pd.DataFrame, target_recall: float = 0.95) -> Dict[str, object]:
    skf = StratifiedKFold(n_splits=5, shuffle=True, random_state=42)
    max_k = int(df_cand.groupby("material_id").size().max())
    best_k, best_pass_ratio = max_k, 1.0
    for k in range(1, max_k + 1):
        val_recalls, val_pass_ratios = [], []
        for _, val_idx in skf.split(df_mat, df_mat["orbital_class"]):
            val_ids = set(df_mat.iloc[val_idx]["material_id"])
            sub = df_cand[df_cand["material_id"].isin(val_ids)]
            hits, ratios = [], []
            for _, g in sub.groupby("material_id"):
                g_sorted = g.sort_values("e1_rel_mev")
                kept = g_sorted.head(k)
                hits.append(int(kept["is_exp_ground_state"].any()))
                ratios.append(len(kept) / len(g_sorted))
            val_recalls.append(float(np.mean(hits)))
            val_pass_ratios.append(float(np.mean(ratios)))
        if float(np.mean(val_recalls)) >= target_recall:
            best_k, best_pass_ratio = k, float(np.mean(val_pass_ratios))
            break
    return {
        "mode": "FIXED_TOP_K_FALLBACK",
        "optimal_K": best_k,
        "mean_val_pass_ratio": round(best_pass_ratio, 4),
        "falsification_topk_cost_loss": bool(best_pass_ratio > 0.50),
    }


def run_stratified_calibration(
    materials_csv: Path,
    candidates_csv: Path,
    output_json: Path,
    corr_threshold: float = 0.30,
    target_recall: float = 0.95,
    heavy_cost_limit: float = 0.50,
) -> Dict[str, object]:
    if not materials_csv.exists() or not candidates_csv.exists():
        blocked = {
            "status": "BLOCKED_MISSING_PRIMARY_ENERGY_TABLE",
            "reason": "arXiv:2601.15735 の生DFTエネルギーCSVが未配置のため、捏造防止ゲートにより校正確定を停止。",
            "expected_files": [str(materials_csv), str(candidates_csv)],
        }
        output_json.write_text(json.dumps(blocked, indent=2, ensure_ascii=False))
        return blocked

    df_mat = pd.read_csv(materials_csv)
    df_cand = pd.read_csv(candidates_csv)
    assert REQ_MAT_COLS.issubset(df_mat.columns), f"欠損列(materials): {REQ_MAT_COLS - set(df_mat.columns)}"
    assert REQ_CAND_COLS.issubset(df_cand.columns), f"欠損列(candidates): {REQ_CAND_COLS - set(df_cand.columns)}"

    r_comp, p_comp, rho_comp = evaluate_proxy_correlation(df_mat, "chi_comp")
    r_sdft, p_sdft, rho_sdft = evaluate_proxy_correlation(df_mat, "chi_sdft")

    audit: Dict[str, object] = {
        "status": "COMPLETED",
        "n_materials": int(len(df_mat)),
        "correlation_audit": {
            "chi_comp": {"r_pb": round(r_comp, 4), "p": round(p_comp, 4), "spearman": round(rho_comp, 4)},
            "chi_sdft": {"r_pb": round(r_sdft, 4), "p": round(p_sdft, 4), "spearman": round(rho_sdft, 4)},
        },
        "falsification_flags": {},
    }

    if r_comp >= corr_threshold and p_comp < 0.05:
        active_proxy, active_mode = "chi_comp", "ADAPTIVE_WINDOW_COMP"
    elif r_sdft >= corr_threshold and p_sdft < 0.05:
        active_proxy, active_mode = "chi_sdft", "ADAPTIVE_WINDOW_SDFT"
    else:
        audit["falsification_flags"]["proxy_correlation_collapse"] = True
        audit["calibration_result"] = optimize_fixed_top_k(df_cand, df_mat, target_recall)
        output_json.write_text(json.dumps(audit, indent=2, ensure_ascii=False))
        return audit

    audit["falsification_flags"]["proxy_correlation_collapse"] = False
    skf = StratifiedKFold(n_splits=5, shuffle=True, random_state=42)
    mat_lookup = df_mat.set_index("material_id").to_dict(orient="index")
    best = {"alpha": None, "beta": None, "mean_pass": 1.0, "heavy_pass": 1.0, "recall": 0.0}

    for alpha in np.linspace(2.0, 12.0, 21):
        for beta in np.linspace(0.0, 6.0, 25):
            recalls, passes, heavy_passes = [], [], []
            for _, val_idx in skf.split(df_mat, df_mat["orbital_class"]):
                val_ids = set(df_mat.iloc[val_idx]["material_id"])
                for mid, g in df_cand[df_cand["material_id"].isin(val_ids)].groupby("material_id"):
                    meta = mat_lookup[mid]
                    e_win = DELTA_E_BASE_MEV * alpha * (1.0 + beta * float(meta[active_proxy])**2) * float(meta["gamma_frust"])
                    kept = g[g["e1_rel_mev"] <= e_win]
                    if len(kept) == 0:
                        kept = g.nsmallest(1, "e1_rel_mev")
                    recalls.append(int(kept["is_exp_ground_state"].any()))
                    ratio = len(kept) / len(g)
                    passes.append(ratio)
                    if meta["orbital_class"] == "5d_4f_5f":
                        heavy_passes.append(ratio)
            mean_rec, mean_pass = float(np.mean(recalls)), float(np.mean(passes))
            heavy_pass = float(np.mean(heavy_passes)) if heavy_passes else 0.0
            if mean_rec >= target_recall and mean_pass < best["mean_pass"]:
                best = {
                    "alpha": round(float(alpha), 3), "beta": round(float(beta), 3),
                    "mean_pass": round(mean_pass, 4), "heavy_pass": round(heavy_pass, 4),
                    "recall": round(mean_rec, 4),
                }

    cost_diverged = bool(best["heavy_pass"] > heavy_cost_limit)
    audit["falsification_flags"]["heavy_element_cost_divergence"] = cost_diverged
    audit["calibration_result"] = {
        "mode": active_mode if not cost_diverged else f"{active_mode}_RESTRICTED_TO_3D_4D",
        "active_proxy": active_proxy,
        **best,
    }
    output_json.write_text(json.dumps(audit, indent=2, ensure_ascii=False))
    return audit
