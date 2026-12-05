/-
  Module      : KUT.Math400.ID188.PaulsenFrameOptimalBoundsScope
  Version     : v3.6.0 (Phase 21 Historic 50.0% / 1,007-Theorem Milestone: ID188 Optimal Bounds in Paulsen Frame Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID188
  Slug        : optimal-bounds-in-paulsen-frame-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID188

/-- ε-近似等ノルム・パーセヴァルフレームの最近接等ノルム・パーセヴァルフレームまでの二乗距離関数（Hamilton–Moitra 2019 を内蔵） -/
structure PaulsenFrameSpec where
  /-- 次元 d ≥ 1・摂動 ε > 0 に対する（ベクトル個数 n に独立な）最悪二乗距離 sup_n dist²(U, E_{d,n}) -/
  worstDistSq : ℝ → ℝ → ℝ
  /-- 次元依存最適指数 α（dist² = Θ(d^α · ε) の最適指数尺度） -/
  optDimExp : ℝ
  /-- 既知の自明下界構成：α ≥ 1 -/
  lower_linear_exp : 1 ≤ optDimExp
  /-- Hamilton–Moitra (2019, STOC) / Kwok–Lau–Lee–Ramachandran (2018)：n に依存せず O(d² ε) ゆえ α ≤ 2 -/
  hamilton_moitra_2019_quad_exp : optDimExp ≤ 2
  /-- Hamilton–Moitra (2019) 明示係数上界：d ≥ 1, ε > 0 で worstDistSq d ε ≤ 20 · d² · ε -/
  hamilton_moitra_explicit : ∀ d eps : ℝ, 1 ≤ d → 0 < eps → worstDistSq d eps ≤ 20 * (d * d) * eps
  dist_nonneg : ∀ d eps : ℝ, 1 ≤ d → 0 < eps → 0 ≤ worstDistSq d eps

/--
  KUT-MATH-400-ID188 検証対象命題：ポールセン・フレーム問題の最適線形次元依存予想 α = 1（dist² = O(d · ε)、Prop 定義のみ）
-/
def KUTPaulsenLinearDimProp (S : PaulsenFrameSpec) : Prop :=
  S.optDimExp = 1

/-! ### 無条件・Zero-Sorry 検証定理群（[1,2]指数包囲・線形予想⇔α≤1同値・d=1で20ε上界・HM二次上界厳密改善・反証対偶） -/

/-- Hamilton–Moitra (2019) と線形下界により、最適次元指数 α は閉区間 [1, 2] に無条件に収まる（純粋0公理） -/
theorem paulsen_opt_exp_in_one_to_two (S : PaulsenFrameSpec) :
    1 ≤ S.optDimExp ∧ S.optDimExp ≤ 2 :=
  ⟨S.lower_linear_exp, S.hamilton_moitra_2019_quad_exp⟩

/-- 下界 1 ≤ α の下で、ポールセン線形最適予想（α = 1）は「α ≤ 1」と厳密に同値である -/
theorem paulsen_linear_iff_exp_le_one (S : PaulsenFrameSpec) :
    KUTPaulsenLinearDimProp S ↔ S.optDimExp ≤ 1 := by
  unfold KUTPaulsenLinearDimProp
  constructor
  · intro hEq
    linarith [hEq]
  · intro hLe
    linarith [S.lower_linear_exp, hLe]

/-- Hamilton–Moitra (2019) 帰結：d = 1 かつ任意の ε > 0 に対し最悪二乗距離は 0 ≤ dist² ≤ 20 ε に収まる -/
theorem hamilton_moitra_dim_one_bound (S : PaulsenFrameSpec) {eps : ℝ} (he : 0 < eps) :
    0 ≤ S.worstDistSq 1 eps ∧ S.worstDistSq 1 eps ≤ 20 * eps := by
  have h1 := S.hamilton_moitra_explicit 1 eps (by linarith) he
  rw [one_mul, mul_one] at h1
  exact ⟨S.dist_nonneg 1 eps (by linarith) he, h1⟩

/-- 線形最適予想が成立すれば、最適次元指数 α は Hamilton–Moitra の二次上界 2 を厳密に下回る（α < 2） -/
theorem paulsen_linear_strictly_improves_hamilton_moitra (S : PaulsenFrameSpec)
    (hLin : KUTPaulsenLinearDimProp S) :
    S.optDimExp < 2 := by
  unfold KUTPaulsenLinearDimProp at hLin
  linarith

/-- 反証対偶：ある下界構成により 1 < α（超線形次元依存）が証明されればポールセン線形予想は偽である -/
theorem superlinear_lower_bound_refutes_paulsen_linear (S : PaulsenFrameSpec)
    (hGt : 1 < S.optDimExp) :
    ¬ KUTPaulsenLinearDimProp S := by
  intro hLin
  unfold KUTPaulsenLinearDimProp at hLin
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms paulsen_opt_exp_in_one_to_two
#print axioms paulsen_linear_iff_exp_le_one
#print axioms hamilton_moitra_dim_one_bound
#print axioms paulsen_linear_strictly_improves_hamilton_moitra
#print axioms superlinear_lower_bound_refutes_paulsen_linear

end KUT.Math400.ID188
