/-
  Module      : KUT.Math400.ID130.BirchOptimalVariablesScope
  Version     : v3.1.0 (Phase 16 Continuous ID001-ID139 Closure: ID130 Optimal Variable Bounds in Birch's Theorem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID130
  Slug        : optimal-variable-bounds-in-birch-s-theorem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID130

/-- Birch (1962) の指数的変数閾値 (d - 1) · 2^d -/
def birch1962Bound (d : ℕ) : ℕ :=
  (d - 1) * 2 ^ d

/-- 予想される最適二次変数閾値 d² + 1（次数 d 斉次形式のハッセ原理・非自明有理零点基準） -/
def optimalQuadBound (d : ℕ) : ℕ :=
  d * d + 1

/-- 次数 d・変数数 n の非特異斉次形式におけるハッセ原理（Birch 1962 ＆ Hooley 1988 を内蔵）の契約仕様 -/
structure BirchVariableSpec where
  /-- 次数 d・n 変数の非特異斉次形式でハッセ原理（局所可解 ⇒ 大域有理零点）が常に成立する述語 -/
  HasHassePrinciple : ℕ → ℕ → Prop
  /-- Birch (1962) 定理：n > (d - 1)·2^d ならば円周法によりハッセ原理が成立 -/
  birch_1962_theorem : ∀ d n : ℕ, 2 ≤ d → birch1962Bound d < n → HasHassePrinciple d n
  /-- Hooley (1988) 定理：3 次非特異斉次形式（d = 3）では n ≥ 9 でハッセ原理が成立 -/
  hooley_1988_cubic : ∀ n : ℕ, 9 ≤ n → HasHassePrinciple 3 n

/--
  KUT-MATH-400-ID130 検証対象命題：バーチの定理における最適二次変数上界予想（Prop 定義のみ）
  すべての次数 d ≥ 2 と変数数 n ≥ d² + 1 に対して非特異斉次形式のハッセ原理が成立する。
-/
def KUTBirchOptimalQuadraticProp (S : BirchVariableSpec) : Prop :=
  ∀ d n : ℕ, 2 ≤ d → optimalQuadBound d ≤ n → S.HasHassePrinciple d n

/-! ### 無条件・Zero-Sorry 検証定理群（具体値d=2,3,4カーネル検証・4次17変数導出・Hooley3次改善・反例Birch以下強制・反証対偶） -/

/-- 具体閾値カーネル検証：d=2 で (4, 5)、d=3 で (16, 10)、d=4 で (48, 17)（純粋0公理） -/
theorem birch_1962_vs_quadratic_concrete :
    birch1962Bound 2 = 4 ∧ optimalQuadBound 2 = 5 ∧
    birch1962Bound 3 = 16 ∧ optimalQuadBound 3 = 10 ∧
    birch1962Bound 4 = 48 ∧ optimalQuadBound 4 = 17 := by
  unfold birch1962Bound optimalQuadBound
  decide

/-- 最適二次上界予想が成立すれば、4 次非特異斉次形式（d = 4）は Birch 閾値 49 を大幅に下回る n = 17 変数でハッセ原理を満たす（純粋0公理） -/
theorem optimal_quad_covers_quartics_n17 (S : BirchVariableSpec)
    (hOpt : KUTBirchOptimalQuadraticProp S) :
    S.HasHassePrinciple 4 17 :=
  hOpt 4 17 (by decide) (by unfold optimalQuadBound; decide)

/-- Hooley (1988) 帰結：3 次非特異形式は Birch 閾値 16 を下回る n = 9 変数で無条件にハッセ原理を満たす（純粋0公理） -/
theorem hooley_beats_birch_for_cubics (S : BirchVariableSpec) :
    S.HasHassePrinciple 3 9 ∧ 9 ≤ birch1962Bound 3 :=
  ⟨S.hooley_1988_cubic 9 (by decide), by unfold birch1962Bound; decide⟩

/-- Birch (1962) 対偶：次数 d ≥ 2 でハッセ原理が破綻する n 変数非特異形式は必然的に n ≤ (d - 1)·2^d を満たす -/
theorem hasse_counterexample_below_birch_bound (S : BirchVariableSpec) {d n : ℕ}
    (hd : 2 ≤ d) (hFail : ¬ S.HasHassePrinciple d n) :
    n ≤ birch1962Bound d := by
  by_cases hgt : birch1962Bound d < n
  · exact absurd (S.birch_1962_theorem d n hd hgt) hFail
  · omega

/-- 反証対偶：ある次数 d ≥ 2 と n ≥ d² + 1 でハッセ原理に反する非特異斉次形式が存在すれば最適二次上界予想は偽（純粋0公理） -/
theorem failing_form_above_quad_refutes_optimal (S : BirchVariableSpec) {d n : ℕ}
    (hd : 2 ≤ d) (hn : optimalQuadBound d ≤ n) (hFail : ¬ S.HasHassePrinciple d n) :
    ¬ KUTBirchOptimalQuadraticProp S :=
  fun hOpt => hFail (hOpt d n hd hn)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms birch_1962_vs_quadratic_concrete
#print axioms optimal_quad_covers_quartics_n17
#print axioms hooley_beats_birch_for_cubics
#print axioms hasse_counterexample_below_birch_bound
#print axioms failing_form_above_quad_refutes_optimal

end KUT.Math400.ID130
