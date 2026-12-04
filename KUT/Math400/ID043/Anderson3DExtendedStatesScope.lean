/-
  Module      : KUT.Math400.ID043.Anderson3DExtendedStatesScope
  Version     : v2.3.0 (Phase 8 Continuous Cluster: ID043 Extended States in 3D Anderson Model, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID043
  Slug        : extended-states-in-3d-anderson-model
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID043

/-- 3次元格子 ℤ^3 上のアンダーソン・ランダムシュレーディンガー作用素における移動度端・非局在スペクトル幅の契約仕様 -/
structure Anderson3DSpec where
  /-- 金属・絶縁体転移の臨界無秩序強度 W_c > 0 -/
  criticalDisorder : ℝ
  wc_pos : 0 < criticalDisorder
  /-- 無秩序強度 W > 0 に対する絶対連続（広がった状態）スペクトル帯域幅 Δ_ac(W) ≥ 0 -/
  acSpectrumWidth : ℝ → ℝ
  width_nonneg : ∀ W : ℝ, 0 < W → 0 ≤ acSpectrumWidth W
  /-- Fröhlich–Spencer (1983) / Aizenman–Molchanov (1993)：強無秩序領域 W ≥ W_c では完全アンダーソン局在（Δ_ac(W) = 0） -/
  localized_at_strong_disorder : ∀ W : ℝ, criticalDisorder ≤ W → acSpectrumWidth W = 0

/--
  KUT-MATH-400-ID043 検証対象命題：3次元アンダーソン模型の弱無秩序領域における広がった状態（絶対連続スペクトル）の存在（Prop 定義のみ）
  すべての弱無秩序強度 0 < W < W_c に対して絶対連続スペクトル帯域幅が厳密に正（0 < Δ_ac(W)）である。
-/
def KUTAnderson3DExtendedStatesProp (A : Anderson3DSpec) : Prop :=
  ∀ W : ℝ, 0 < W → W < A.criticalDisorder → 0 < A.acSpectrumWidth W

/-! ### 無条件・Zero-Sorry 検証定理群（半臨界無秩序での非局在・金属絶縁体対比・強無秩序局在・弱無秩序帯域正値・反証対偶） -/

/-- 3次元非局在予想が成立すれば、半臨界無秩序強度 W = W_c / 2 で広がった状態（0 < Δ_ac）が存在する -/
theorem anderson3d_extended_at_half_wc (A : Anderson3DSpec)
    (hExt : KUTAnderson3DExtendedStatesProp A) :
    0 < A.acSpectrumWidth (A.criticalDisorder / 2) :=
  hExt (A.criticalDisorder / 2) (by linarith [A.wc_pos]) (by linarith [A.wc_pos])

/-- 金属・絶縁体転移の厳密対比：弱無秩序 W₁ < W_c の絶対連続帯域幅は強無秩序 W₂ ≥ W_c の幅（0）を厳密に上回る -/
theorem anderson3d_metal_insulator_contrast (A : Anderson3DSpec)
    (hExt : KUTAnderson3DExtendedStatesProp A) {W₁ W₂ : ℝ}
    (hW1pos : 0 < W₁) (hW1lt : W₁ < A.criticalDisorder) (hW2ge : A.criticalDisorder ≤ W₂) :
    A.acSpectrumWidth W₂ < A.acSpectrumWidth W₁ := by
  rw [A.localized_at_strong_disorder W₂ hW2ge]
  exact hExt W₁ hW1pos hW1lt

/-- 強無秩序局在領域の無条件帰結：W = 2 · W_c では絶対連続スペクトル幅が 0 である -/
theorem anderson3d_double_wc_is_localized (A : Anderson3DSpec) :
    A.acSpectrumWidth (2 * A.criticalDisorder) = 0 :=
  A.localized_at_strong_disorder (2 * A.criticalDisorder) (by linarith [A.wc_pos])

/-- 弱無秩序領域の任意の W ∈ (0, W_c) で、非局在予想の下では絶対連続スペクトル幅は非零である -/
theorem anderson3d_weak_disorder_width_ne_zero (A : Anderson3DSpec)
    (hExt : KUTAnderson3DExtendedStatesProp A) {W : ℝ}
    (hWpos : 0 < W) (hWlt : W < A.criticalDisorder) :
    A.acSpectrumWidth W ≠ 0 :=
  ne_of_gt (hExt W hWpos hWlt)

/-- 反証対偶：ある弱無秩序強度 W ∈ (0, W_c) で完全純点局在（Δ_ac(W) = 0）が生じれば3次元非局在予想は偽 -/
theorem weak_disorder_localization_refutes_anderson3d (A : Anderson3DSpec) {W : ℝ}
    (hWpos : 0 < W) (hWlt : W < A.criticalDisorder) (hZero : A.acSpectrumWidth W = 0) :
    ¬ KUTAnderson3DExtendedStatesProp A := by
  intro hExt
  have hpos := hExt W hWpos hWlt
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms anderson3d_extended_at_half_wc
#print axioms anderson3d_metal_insulator_contrast
#print axioms anderson3d_double_wc_is_localized
#print axioms anderson3d_weak_disorder_width_ne_zero
#print axioms weak_disorder_localization_refutes_anderson3d

end KUT.Math400.ID043
