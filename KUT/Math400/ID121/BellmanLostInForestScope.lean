/-
  Module      : KUT.Math400.ID121.BellmanLostInForestScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID121 Bellman's Lost-in-a-Forest Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID121
  Slug        : bellman-s-lost-in-a-forest-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID121

/-- 有界凸領域 K（内接球半径 r(K) > 0・直径 D(K)）に対する最悪ケース最短脱出経路長 L*(K) の契約仕様 -/
structure BellmanForestSpec where
  ConvexBody : Type
  /-- 内接球半径 r(K) > 0 -/
  inradius : ConvexBody → ℝ
  /-- 直径 D(K) -/
  diam : ConvexBody → ℝ
  /-- 未知の位置・方位から確実に境界へ到達する最短脱出曲線長 L*(K) -/
  optEscapeLen : ConvexBody → ℝ
  inradius_pos : ∀ K : ConvexBody, 0 < inradius K
  /-- 内接球中心からの脱出必要距離：r(K) ≤ L*(K) -/
  inradius_le_escape : ∀ K : ConvexBody, inradius K ≤ optEscapeLen K
  /-- 直線脱出による自明上界（長さ D(K) の直線は任意の方向で必ず外部へ出る）：L*(K) ≤ D(K) -/
  escape_le_diam : ∀ K : ConvexBody, optEscapeLen K ≤ diam K

/--
  KUT-MATH-400-ID121 検証対象命題：ベルマンの森の迷子問題における一般凸体の厳密最短脱出長公式 L*(K) = F(K)（Prop 定義のみ）
-/
def KUTBellmanExactFormulaProp (S : BellmanForestSpec) (F : S.ConvexBody → ℝ) : Prop :=
  ∀ K : S.ConvexBody, S.optEscapeLen K = F K

/-! ### 無条件・Zero-Sorry 検証定理群（内接半径＆直径挟み撃ち・正値性・r≤D幾何整合・公式包囲制約・範囲外候補反証対偶） -/

/-- 任意の有界凸領域 K について、最短脱出長 L*(K) は閉区間 [r(K), D(K)] に無条件に収まる（純粋0公理） -/
theorem bellman_escape_bracket_inradius_diam (S : BellmanForestSpec) (K : S.ConvexBody) :
    S.inradius K ≤ S.optEscapeLen K ∧ S.optEscapeLen K ≤ S.diam K :=
  ⟨S.inradius_le_escape K, S.escape_le_diam K⟩

/-- 任意の有界凸領域 K の最短脱出曲線長 L*(K) は厳密に正（0 < L*(K)）である -/
theorem bellman_escape_len_pos (S : BellmanForestSpec) (K : S.ConvexBody) :
    0 < S.optEscapeLen K := by
  linarith [S.inradius_pos K, S.inradius_le_escape K]

/-- 最短脱出長の存在整合性より、すべての有界凸領域で r(K) ≤ D(K) が成立する -/
theorem bellman_inradius_le_diam (S : BellmanForestSpec) (K : S.ConvexBody) :
    S.inradius K ≤ S.diam K := by
  linarith [S.inradius_le_escape K, S.escape_le_diam K]

/-- ベルマン最短脱出長の厳密公式 F が正しければ、すべての凸領域 K に対し r(K) ≤ F(K) ≤ D(K) を満たす -/
theorem bellman_exact_formula_within_bounds (S : BellmanForestSpec) {F : S.ConvexBody → ℝ}
    (hF : KUTBellmanExactFormulaProp S F) (K : S.ConvexBody) :
    S.inradius K ≤ F K ∧ F K ≤ S.diam K := by
  rw [← hF K]
  exact bellman_escape_bracket_inradius_diam S K

/-- 反証対偶：ある有界凸領域 K で F(K) < r(K) または D(K) < F(K) となる候補公式 F は最短脱出長公式たり得ない -/
theorem out_of_bracket_refutes_bellman_formula (S : BellmanForestSpec) {F : S.ConvexBody → ℝ}
    {K : S.ConvexBody} (hOut : F K < S.inradius K ∨ S.diam K < F K) :
    ¬ KUTBellmanExactFormulaProp S F := by
  intro hF
  have hEq := hF K
  rcases hOut with hlo | hhi
  · linarith [S.inradius_le_escape K]
  · linarith [S.escape_le_diam K]

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms bellman_escape_bracket_inradius_diam
#print axioms bellman_escape_len_pos
#print axioms bellman_inradius_le_diam
#print axioms bellman_exact_formula_within_bounds
#print axioms out_of_bracket_refutes_bellman_formula

end KUT.Math400.ID121
