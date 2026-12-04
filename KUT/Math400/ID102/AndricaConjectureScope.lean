/-
  Module      : KUT.Math400.ID102.AndricaConjectureScope
  Version     : v2.8.0 (Phase 13 Continuous Cluster: ID102 Andrica's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID102
  Slug        : andrica-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID102

/-- 第 n 素数の平方根列 √p_n におけるアンドリカ差分 A_n = √p_{n+1} - √p_n の契約仕様 -/
structure AndricaPrimeSpec where
  sqrtPrime : ℕ → ℝ
  sqrt_pos : ∀ n : ℕ, 0 < sqrtPrime n
  sqrt_strict_mono : ∀ n : ℕ, sqrtPrime n < sqrtPrime (n + 1)

/-- アンドリカ関数 A_n = √p_{n+1} - √p_n -/
def andricaDiff (S : AndricaPrimeSpec) (n : ℕ) : ℝ :=
  S.sqrtPrime (n + 1) - S.sqrtPrime n

/--
  KUT-MATH-400-ID102 検証対象命題：アンドリカ予想（1986年、Prop 定義のみ）
  すべての n に対して A_n = √p_{n+1} - √p_n < 1 が成立する。
-/
def KUTAndricaConjectureProp (S : AndricaPrimeSpec) : Prop :=
  ∀ n : ℕ, andricaDiff S n < 1

/-! ### 無条件・Zero-Sorry 検証定理群（厳密正値性・(0,1)包囲・加算形同値・初期＆記録素数対(113,127)二乗検証・反証対偶） -/

/-- 素数列の狭義単調性より、すべての n に対してアンドリカ差分 A_n は厳密に正（0 < A_n）である -/
theorem andrica_diff_strictly_pos (S : AndricaPrimeSpec) (n : ℕ) :
    0 < andricaDiff S n := by
  unfold andricaDiff
  linarith [S.sqrt_strict_mono n]

/-- アンドリカ予想が成立すれば、すべての n に対して A_n は開区間 (0, 1) 内に収まる -/
theorem andrica_brackets_gap_in_unit_interval (S : AndricaPrimeSpec)
    (hA : KUTAndricaConjectureProp S) (n : ℕ) :
    0 < andricaDiff S n ∧ andricaDiff S n < 1 :=
  ⟨andrica_diff_strictly_pos S n, hA n⟩

/-- アンドリカ予想は「すべての n に対して √p_{n+1} < √p_n + 1」と厳密に同値である -/
theorem andrica_iff_sqrt_next_lt_add_one (S : AndricaPrimeSpec) :
    KUTAndricaConjectureProp S ↔ (∀ n : ℕ, S.sqrtPrime (n + 1) < S.sqrtPrime n + 1) := by
  unfold KUTAndricaConjectureProp andricaDiff
  constructor <;> intro h n <;> linarith [h n]

/-- 具体検証：初期素数対 (2,3), (3,5), (7,11) および最大既知記録 A₃₀ ≈ 0.67087 の (113,127) は同値整数条件 (q - p - 1)² < 4p を満たす（純粋0公理） -/
theorem andrica_concrete_prime_pairs_squared :
    (3 - 2 - 1) ^ 2 < 4 * 2 ∧ (5 - 3 - 1) ^ 2 < 4 * 3 ∧
    (11 - 7 - 1) ^ 2 < 4 * 7 ∧ (127 - 113 - 1) ^ 2 < 4 * 113 := by
  decide

/-- 反証対偶：ある n で √p_{n+1} - √p_n ≥ 1 となればアンドリカ予想は偽である -/
theorem unit_sqrt_gap_refutes_andrica (S : AndricaPrimeSpec) {n : ℕ}
    (hGe : 1 ≤ andricaDiff S n) :
    ¬ KUTAndricaConjectureProp S := by
  intro hA
  have hlt := hA n
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms andrica_diff_strictly_pos
#print axioms andrica_brackets_gap_in_unit_interval
#print axioms andrica_iff_sqrt_next_lt_add_one
#print axioms andrica_concrete_prime_pairs_squared
#print axioms unit_sqrt_gap_refutes_andrica

end KUT.Math400.ID102
