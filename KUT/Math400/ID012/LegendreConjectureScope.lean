/-
  Module      : KUT.Math400.ID012.LegendreConjectureScope
  Version     : v1.8.0 (Phase 3 Cluster: ID012 Legendre's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID012
  Slug        : legendre-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KUT.Math400.ID012

/-- 連続平方数 n^2 と (n+1)^2 の開区間内に素数が存在する述語 -/
def HasPrimeBetweenSquares (n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/--
  KUT-MATH-400-ID012 検証対象命題：ルジャンドル予想（Prop 定義のみ。公理化しない）
  すべての正整数 n ≥ 1 に対して n^2 < p < (n+1)^2 を満たす素数 p が存在する。
-/
def KUTLegendreConjectureProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → HasPrimeBetweenSquares n

/-- オッパーマン予想（より強い短区間予想）：n ≥ 2 に対し (n^2 - n, n^2) と (n^2, n^2 + n) の双方に素数が存在 -/
def OppermannConjectureProp : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ p : ℕ, Nat.Prime p ∧ n ^ 2 - n < p ∧ p < n ^ 2) ∧
    (∃ q : ℕ, Nat.Prime q ∧ n ^ 2 < q ∧ q < n ^ 2 + n)

/-! ### 無条件・Zero-Sorry 検証定理群（オッパーマン含意・区間幅・BHP指数階層・基底検証・反証対偶） -/

/-- オッパーマン予想が成立すれば、n = 1 の基底と合わせてルジャンドル予想が全 n ≥ 1 で従う -/
theorem oppermann_implies_legendre (hOpp : OppermannConjectureProp) :
    KUTLegendreConjectureProp := by
  intro n hn
  by_cases h1 : n = 1
  · subst h1
    exact ⟨2, by decide, by omega, by omega⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨q, hqPrime, hqLo, hqHi⟩ := (hOpp n hn2).2
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    exact ⟨q, hqPrime, hqLo, by omega⟩

/-- 連続平方数区間の正確な幅：(n+1)^2 - n^2 = 2n + 1 -/
theorem consecutive_squares_width (n : ℕ) :
    (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 := by
  have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

/-- Baker–Harman–Pintz (2001) の無条件短区間素数指数 0.525 と臨界指数 1/2 の階層 -/
theorem baker_harman_pintz_exponent_hierarchy :
    (1 : ℝ) / 2 < (525 : ℝ) / 1000 ∧ (525 : ℝ) / 1000 < 1 := by
  constructor <;> linarith

/-- 初期区間 n = 1..5（1^2..6^2）に対するルジャンドル素数証人（2, 5, 11, 17, 29）のカーネル検証 -/
theorem legendre_base_witnesses_1_to_5 :
    HasPrimeBetweenSquares 1 ∧ HasPrimeBetweenSquares 2 ∧
    HasPrimeBetweenSquares 3 ∧ HasPrimeBetweenSquares 4 ∧
    HasPrimeBetweenSquares 5 :=
  ⟨⟨2, by decide, by omega, by omega⟩,
   ⟨5, by decide, by omega, by omega⟩,
   ⟨11, by decide, by omega, by omega⟩,
   ⟨17, by decide, by omega, by omega⟩,
   ⟨29, by decide, by omega, by omega⟩⟩

/-- 反証対偶：素数を含まない平方数区間 (n^2, (n+1)^2)（n ≥ 1）が1つでも存在すればルジャンドル予想は偽 -/
theorem empty_square_gap_refutes_legendre {n : ℕ} (hn : 1 ≤ n)
    (hNo : ¬ HasPrimeBetweenSquares n) :
    ¬ KUTLegendreConjectureProp := by
  intro hL
  exact hNo (hL n hn)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms oppermann_implies_legendre
#print axioms consecutive_squares_width
#print axioms baker_harman_pintz_exponent_hierarchy
#print axioms legendre_base_witnesses_1_to_5
#print axioms empty_square_gap_refutes_legendre

end KUT.Math400.ID012
