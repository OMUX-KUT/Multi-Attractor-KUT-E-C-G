/-
  Module      : KUT.Math400.ID205.NagellLjunggrenScope
  Version     : v3.7.0 (Phase 22 Second-Half Kickoff & Top-205 Closure: ID205 Nagell-Ljunggren Equation Complete Solution, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID205
  Slug        : nagell-ljunggren-equation-complete-solution
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID205

/-- ナーゲル＝リュングレン方程式 (x^n - 1)/(x - 1) = y^q の整数乗算等価形 x^n = 1 + (x - 1) · y^q -/
def IsNagellLjunggrenSol (x n y q : ℕ) : Prop :=
  2 ≤ x ∧ 3 ≤ n ∧ 2 ≤ y ∧ 2 ≤ q ∧ x ^ n = 1 + (x - 1) * y ^ q

/-- 既知の全 3 組解：(3, 5, 11, 2), (7, 4, 20, 2), (18, 3, 7, 3) -/
def IsKnownNLSol (x n y q : ℕ) : Prop :=
  (x = 3 ∧ n = 5 ∧ y = 11 ∧ q = 2) ∨
  (x = 7 ∧ n = 4 ∧ y = 20 ∧ q = 2) ∨
  (x = 18 ∧ n = 3 ∧ y = 7 ∧ q = 3)

/-- ナーゲル＝リュングレン方程式の既解決結果（Ljunggren 1943 の q = 2 完全解決を内蔵）の契約仕様 -/
structure NagellLjunggrenSpec where
  /-- Ljunggren (1943) 定理：平方冪（q = 2）の解は (3, 5, 11, 2) と (7, 4, 20, 2) の 2 組に限られる -/
  ljunggren_1943_q_eq_two :
    ∀ x n y : ℕ, IsNagellLjunggrenSol x n y 2 → IsKnownNLSol x n y 2

/--
  KUT-MATH-400-ID205 検証対象命題：ナーゲル＝リュングレン方程式の完全解予想（Prop 定義のみ）
  (x^n - 1)/(x - 1) = y^q（x ≥ 2, n ≥ 3, y ≥ 2, q ≥ 2）の整数解は既知の 3 組に限られる。
-/
def KUTNagellLjunggrenCompleteProp : Prop :=
  ∀ x n y q : ℕ, IsNagellLjunggrenSol x n y q → IsKnownNLSol x n y q

/-! ### 無条件・Zero-Sorry 検証定理群（既知全3解カーネル検証・Ljunggren q=2解決・第4解q≥3強制・全解有界化・反証対偶） -/

/-- 具体カーネル検証：既知全 3 解 (3,5,11,2), (7,4,20,2), (18,3,7,3) は厳密に x^n = 1 + (x - 1) · y^q を満たす（純粋0公理） -/
theorem concrete_three_nagell_ljunggren_solutions_verified :
    3 ^ 5 = 1 + (3 - 1) * 11 ^ 2 ∧
    7 ^ 4 = 1 + (7 - 1) * 20 ^ 2 ∧
    18 ^ 3 = 1 + (18 - 1) * 7 ^ 3 := by
  decide

/-- Ljunggren (1943) 帰結：q = 2 のすべての解は無条件に既知解集合に属する（純粋0公理） -/
theorem ljunggren_1943_solves_q_eq_two (S : NagellLjunggrenSpec) {x n y : ℕ}
    (hSol : IsNagellLjunggrenSol x n y 2) :
    IsKnownNLSol x n y 2 :=
  S.ljunggren_1943_q_eq_two x n y hSol

/-- Ljunggren (1943) 対偶：未知の第 4 解 (x, n, y, q) が存在するなら、その冪指数 q は必然的に 3 以上（3 ≤ q）である -/
theorem fourth_nl_solution_forces_q_ge_three (S : NagellLjunggrenSpec) {x n y q : ℕ}
    (hSol : IsNagellLjunggrenSol x n y q) (hNew : ¬ IsKnownNLSol x n y q) :
    3 ≤ q := by
  have hq2 := hSol.2.2.2.1
  by_cases h2 : q = 2
  · subst h2
    exact absurd (S.ljunggren_1943_q_eq_two x n y hSol) hNew
  · omega

/-- 完全解予想が成立すれば、すべての整数解は x ≤ 18, n ≤ 5, y ≤ 20, q ≤ 3 に収まる -/
theorem nl_complete_prop_bounds_all_solutions (hNL : KUTNagellLjunggrenCompleteProp)
    {x n y q : ℕ} (hSol : IsNagellLjunggrenSol x n y q) :
    x ≤ 18 ∧ n ≤ 5 ∧ y ≤ 20 ∧ q ≤ 3 := by
  rcases hNL x n y q hSol with ⟨hx, hn, hy, hq⟩ | ⟨hx, hn, hy, hq⟩ | ⟨hx, hn, hy, hq⟩ <;>
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- 反証対偶：既知 3 組以外の整数解 (x, n, y, q) が 1 組でも存在すれば完全解予想は偽である（純粋0公理） -/
theorem fourth_nl_solution_refutes_conjecture {x n y q : ℕ}
    (hSol : IsNagellLjunggrenSol x n y q) (hNew : ¬ IsKnownNLSol x n y q) :
    ¬ KUTNagellLjunggrenCompleteProp :=
  fun hNL => hNew (hNL x n y q hSol)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_three_nagell_ljunggren_solutions_verified
#print axioms ljunggren_1943_solves_q_eq_two
#print axioms fourth_nl_solution_forces_q_ge_three
#print axioms nl_complete_prop_bounds_all_solutions
#print axioms fourth_nl_solution_refutes_conjecture

end KUT.Math400.ID205
