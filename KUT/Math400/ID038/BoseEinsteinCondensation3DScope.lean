/-
  Module      : KUT.Math400.ID038.BoseEinsteinCondensation3DScope
  Version     : v2.2.0 (Phase 7 Continuous Cluster: ID038 Bose-Einstein Condensation in 3D Interacting Bose Gas, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID038
  Slug        : bose-einstein-condensation-in-3d-interacting-bose-gas
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID038

/-- 3次元相互作用ボース気体（連続空間熱力学極限）の凝縮分率・臨界温度契約仕様 -/
structure InteractingBoseGas3DSpec where
  /-- 粒子密度 ρ > 0 -/
  density : ℝ
  density_pos : 0 < density
  /-- 臨界温度 T_c > 0 -/
  criticalTemp : ℝ
  tc_pos : 0 < criticalTemp
  /-- 温度 T ≥ 0 における熱力学極限での凝縮分率 f_0(T) = lim (⟨N_0⟩ / N) ∈ [0, 1] -/
  condensateFraction : ℝ → ℝ
  fraction_nonneg : ∀ T : ℝ, 0 ≤ T → 0 ≤ condensateFraction T
  fraction_le_one : ∀ T : ℝ, 0 ≤ T → condensateFraction T ≤ 1
  /-- 高温無秩序相：T ≥ T_c では長距離非対角秩序（BEC）は消失する -/
  vanishes_above_tc : ∀ T : ℝ, criticalTemp ≤ T → condensateFraction T = 0

/--
  KUT-MATH-400-ID038 検証対象命題：3次元相互作用ボース気体における臨界温度未満での巨視的 BEC 存在（Prop 定義のみ）
  すべての温度 0 ≤ T < T_c に対して凝縮分率が厳密に正（0 < f_0(T)）である。
-/
def KUTBoseEinsteinCondensation3DProp (G : InteractingBoseGas3DSpec) : Prop :=
  ∀ T : ℝ, 0 ≤ T → T < G.criticalTemp → 0 < G.condensateFraction T

/-! ### 無条件・Zero-Sorry 検証定理群（絶対零度BEC・半臨界温度BEC・臨界温度不連続境界・非凝縮分率範囲・反証対偶） -/

/-- 3次元 BEC 予想が成立すれば、絶対零度 T = 0 において巨視的ボース・アインシュタイン凝縮（0 < f_0(0)）が存在する -/
theorem bec_implies_ground_state_condensation (G : InteractingBoseGas3DSpec)
    (hBEC : KUTBoseEinsteinCondensation3DProp G) :
    0 < G.condensateFraction 0 :=
  hBEC 0 (le_refl 0) G.tc_pos

/-- 3次元 BEC 予想が成立すれば、半臨界温度 T = T_c / 2 でも凝縮分率は厳密に正である -/
theorem bec_implies_positive_at_half_tc (G : InteractingBoseGas3DSpec)
    (hBEC : KUTBoseEinsteinCondensation3DProp G) :
    0 < G.condensateFraction (G.criticalTemp / 2) :=
  hBEC (G.criticalTemp / 2) (by linarith [G.tc_pos]) (by linarith [G.tc_pos])

/-- BEC 成立時には、低温 T < T_c の凝縮分率は臨界温度以上の相（f_0(T') = 0）より厳密に大きい -/
theorem bec_strictly_exceeds_high_temp_phase (G : InteractingBoseGas3DSpec)
    (hBEC : KUTBoseEinsteinCondensation3DProp G) {T T' : ℝ}
    (hT0 : 0 ≤ T) (hTlt : T < G.criticalTemp) (hT'ge : G.criticalTemp ≤ T') :
    G.condensateFraction T' < G.condensateFraction T := by
  rw [G.vanishes_above_tc T' hT'ge]
  exact hBEC T hT0 hTlt

/-- 任意の温度 T ≥ 0 において、非凝縮分率 1 - f_0(T) は閉区間 [0, 1] 内に収まる -/
theorem normal_fluid_fraction_bounds (G : InteractingBoseGas3DSpec) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ 1 - G.condensateFraction T ∧ 1 - G.condensateFraction T ≤ 1 := by
  have h0 := G.fraction_nonneg T hT
  have h1 := G.fraction_le_one T hT
  constructor <;> linarith

/-- 反証対偶：ある低温 T ∈ [0, T_c) で凝縮分率が 0 に潰れるならば3次元相互作用 BEC 予想は偽 -/
theorem zero_condensate_below_tc_refutes_bec (G : InteractingBoseGas3DSpec) {T : ℝ}
    (hT0 : 0 ≤ T) (hTlt : T < G.criticalTemp) (hZero : G.condensateFraction T = 0) :
    ¬ KUTBoseEinsteinCondensation3DProp G := by
  intro hBEC
  have hpos := hBEC T hT0 hTlt
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms bec_implies_ground_state_condensation
#print axioms bec_implies_positive_at_half_tc
#print axioms bec_strictly_exceeds_high_temp_phase
#print axioms normal_fluid_fraction_bounds
#print axioms zero_condensate_below_tc_refutes_bec

end KUT.Math400.ID038
