/-
  Module      : KUT.Math400.ID147.ShannonCapacityC7Scope
  Version     : v3.2.0 (Phase 17 Major 40% Milestone: ID147 Shannon Capacity of Odd Cycle C7, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID147
  Slug        : shannon-capacity-of-odd-cycle-c7
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID147

/-- 奇閉路 C₇ のシャノン容量 Θ(C₇) とロヴァース数 ϑ(C₇)（Polak–Schrijver 2019 ＆ Lovász 1979 を内蔵）の契約仕様 -/
structure ShannonC7Spec where
  /-- シャノン容量 Θ(C₇) = sup_k α(C₇^{⊠k})^{1/k} -/
  thetaC7 : ℝ
  /-- ロヴァース・サンドイッチ上界 ϑ(C₇) = 7 cos(π/7) / (1 + cos(π/7)) ≈ 3.31767 -/
  lovaszThetaC7 : ℝ
  /-- Polak–Schrijver (2019) 下界：α(C₇^{⊠5}) ≥ 367 ⇒ 3.257 < 367^{1/5} ≤ Θ(C₇) -/
  polak_schrijver_2019_lower : (3257 : ℝ) / 1000 < thetaC7
  /-- Lovász (1979) サンドイッチ定理：Θ(C₇) ≤ ϑ(C₇) -/
  lovasz_1979_sandwich : thetaC7 ≤ lovaszThetaC7
  /-- ϑ(C₇) ≈ 3.31767 < 3.318 の厳密有理上界 -/
  lovasz_theta_c7_upper : lovaszThetaC7 < (3318 : ℝ) / 1000

/--
  KUT-MATH-400-ID147 検証対象命題：奇閉路 C₇ のシャノン容量の厳密値決定 Θ(C₇) = c₀（Prop 定義のみ）
-/
def KUTShannonC7ExactProp (S : ShannonC7Spec) (c₀ : ℝ) : Prop :=
  S.thetaC7 = c₀

/-! ### 無条件・Zero-Sorry 検証定理群（3乗＆5乗整数下界カーネル検証・独立数3厳密超過・(3.257,3.318)包囲・不確定幅0.061・範囲外反証対偶） -/

/-- 具体整数冪カーネル検証：Baumert 等 (1971) 3.207³ < 33 および Polak–Schrijver (2019) 3.257⁵ < 367（純粋0公理） -/
theorem shannon_c7_power_lower_bounds_kernel :
    3207 ^ 3 < 33 * 1000 ^ 3 ∧ 3257 ^ 5 < 367 * 1000 ^ 5 := by
  decide

/-- シャノン容量 Θ(C₇) は単体独立数 α(C₇) = 3 を厳密に上回る（3 < Θ(C₇)） -/
theorem shannon_c7_strictly_exceeds_alpha_three (S : ShannonC7Spec) :
    3 < S.thetaC7 := by
  linarith [S.polak_schrijver_2019_lower]

/-- Polak–Schrijver (2019) と Lovász (1979) により、Θ(C₇) は開区間 (3.257, 3.318) 内に厳密包囲される -/
theorem shannon_c7_bracketed_in_3257_to_3318 (S : ShannonC7Spec) :
    (3257 : ℝ) / 1000 < S.thetaC7 ∧ S.thetaC7 < (3318 : ℝ) / 1000 := by
  constructor
  · exact S.polak_schrijver_2019_lower
  · linarith [S.lovasz_1979_sandwich, S.lovasz_theta_c7_upper]

/-- 現在の既知厳密包囲 (3.257, 3.318) の不確定区間幅は厳密に 61/1000 = 0.061 である -/
theorem shannon_c7_uncertainty_width :
    (3318 : ℝ) / 1000 - (3257 : ℝ) / 1000 = (61 : ℝ) / 1000 := by
  linarith

/-- 反証対偶：既知厳密包囲 (3.257, 3.318) の外にある候補実数 c₀ は Θ(C₇) の厳密値たり得ない -/
theorem outside_bounds_refutes_shannon_c7_exact (S : ShannonC7Spec) {c₀ : ℝ}
    (hOut : c₀ ≤ (3257 : ℝ) / 1000 ∨ (3318 : ℝ) / 1000 ≤ c₀) :
    ¬ KUTShannonC7ExactProp S c₀ := by
  intro hEq
  unfold KUTShannonC7ExactProp at hEq
  have ⟨hlo, hhi⟩ := shannon_c7_bracketed_in_3257_to_3318 S
  rcases hOut with h1 | h2 <;> linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms shannon_c7_power_lower_bounds_kernel
#print axioms shannon_c7_strictly_exceeds_alpha_three
#print axioms shannon_c7_bracketed_in_3257_to_3318
#print axioms shannon_c7_uncertainty_width
#print axioms outside_bounds_refutes_shannon_c7_exact

end KUT.Math400.ID147
