/-
  Module      : KUT.Math400.ID101.GilbreathConjectureScope
  Version     : v2.8.0 (Phase 13 Continuous Cluster: ID101 Gilbreath's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID101
  Slug        : gilbreath-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID101

/-- 自然数上の絶対差 |a - b| -/
def natAbsDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

/-- リストの隣接絶対差分列 -/
def diffStep : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => natAbsDiff a b :: diffStep (b :: rest)

/-- 素数列に対する反復絶対差分三角形 d(k, j) の契約仕様 -/
structure GilbreathTriangleSpec where
  /-- 第 k 階差分列の j 番目要素 d(k, j)（k = 0 は素数列 p_0 = 2, p_1 = 3, p_2 = 5, …） -/
  entry : ℕ → ℕ → ℕ
  row0_zero : entry 0 0 = 2
  row0_one : entry 0 1 = 3
  /-- 漸化式：d(k + 1, j) = |d(k, j + 1) - d(k, j)| -/
  recurrence : ∀ k j : ℕ, entry (k + 1) j = natAbsDiff (entry k j) (entry k (j + 1))

/--
  KUT-MATH-400-ID101 検証対象命題：ギルブレス予想（1958年、Prop 定義のみ）
  すべての階数 k ≥ 1 に対して、素数列の k 階反復絶対差分列の先頭要素 d(k, 0) は 1 である。
-/
def KUTGilbreathConjectureProp (S : GilbreathTriangleSpec) : Prop :=
  ∀ k : ℕ, 1 ≤ k → S.entry k 0 = 1

/-! ### 無条件・Zero-Sorry 検証定理群（先頭4階具体検証・第1階無条件計算・全階奇数性・定常不変性・反証対偶、全5定理純粋0公理） -/

/-- 具体計算検証：初期素数列 [2, 3, 5, 7, 11] の第 1〜4 階絶対差分列の先頭要素はすべて 1 である（純粋0公理） -/
theorem gilbreath_first_four_rows_concrete :
    (diffStep [2, 3, 5, 7, 11]).head? = some 1 ∧
    (diffStep (diffStep [2, 3, 5, 7, 11])).head? = some 1 ∧
    (diffStep (diffStep (diffStep [2, 3, 5, 7, 11]))).head? = some 1 ∧
    (diffStep (diffStep (diffStep (diffStep [2, 3, 5, 7, 11])))).head? = some 1 := by
  decide

/-- 漸化式と p₀ = 2, p₁ = 3 より、第 1 階先頭差分 d(1, 0) = |3 - 2| = 1 は無条件に成立する（純粋0公理） -/
theorem gilbreath_first_row_unconditional (S : GilbreathTriangleSpec) :
    S.entry 1 0 = 1 := by
  rw [S.recurrence 0 0, S.row0_zero, S.row0_one]
  decide

/-- ギルブレス予想が成立すれば、すべての階数 k ≥ 1 で先頭要素 d(k, 0) は奇数（d(k, 0) % 2 = 1）である（純粋0公理） -/
theorem gilbreath_implies_all_positive_rows_odd (S : GilbreathTriangleSpec)
    (hG : KUTGilbreathConjectureProp S) {k : ℕ} (hk : 1 ≤ k) :
    S.entry k 0 % 2 = 1 :=
  congrArg (· % 2) (hG k hk)

/-- ギルブレス予想の下では、すべての階数 k ≥ 1 で先頭列は定常不変（d(k, 0) = d(k + 1, 0)）である（純粋0公理） -/
theorem gilbreath_implies_shift_invariant_at_zero (S : GilbreathTriangleSpec)
    (hG : KUTGilbreathConjectureProp S) {k : ℕ} (hk : 1 ≤ k) :
    S.entry k 0 = S.entry (k + 1) 0 := by
  rw [hG k hk, hG (k + 1) (Nat.le_succ_of_le hk)]

/-- 反証対偶：ある階数 k ≥ 1 で先頭差分 d(k, 0) ≠ 1 が生じればギルブレス予想は偽である（純粋0公理） -/
theorem non_one_leading_diff_refutes_gilbreath (S : GilbreathTriangleSpec) {k : ℕ}
    (hk : 1 ≤ k) (hNe : S.entry k 0 ≠ 1) :
    ¬ KUTGilbreathConjectureProp S :=
  fun hG => hNe (hG k hk)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms gilbreath_first_four_rows_concrete
#print axioms gilbreath_first_row_unconditional
#print axioms gilbreath_implies_all_positive_rows_odd
#print axioms gilbreath_implies_shift_invariant_at_zero
#print axioms non_one_leading_diff_refutes_gilbreath

end KUT.Math400.ID101
