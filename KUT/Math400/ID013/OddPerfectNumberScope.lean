/-
  Module      : KUT.Math400.ID013.OddPerfectNumberScope
  Version     : v1.8.1 (Phase 3 Cluster: ID013 Existence of Odd Perfect Numbers, Zero-Sorry Fix)
  Archive ID  : KUT-MATH-400-ID013
  Slug        : existence-of-odd-perfect-numbers
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KUT.Math400.ID013

/-- k 以下の n の正の約数の和を計算する再帰関数 -/
def divisorSumUpTo : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, k + 1 => (if (k + 1) ∣ n then k + 1 else 0) + divisorSumUpTo n k

/-- 正の約数和関数 σ(n) = Σ_{d | n} d -/
def divisorSum (n : ℕ) : ℕ :=
  divisorSumUpTo n n

/-- 完全数の定義：n ≥ 1 かつ σ(n) = 2n -/
def IsPerfectNumber (n : ℕ) : Prop :=
  1 ≤ n ∧ divisorSum n = 2 * n

/--
  KUT-MATH-400-ID013 検証対象命題：奇数の完全数非存在予想（Prop 定義のみ。公理化しない）
-/
def KUTNoOddPerfectNumberProp : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ¬ IsPerfectNumber n

/-- オイラーの奇数完全数標準形：n = p^a m^2（p は p ≡ 1 mod 4 の素数、a ≡ 1 mod 4、m は奇数、gcd(p, m) = 1） -/
def EulerOddPerfectForm (n : ℕ) : Prop :=
  ∃ p a m : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ m % 2 = 1 ∧ Nat.Coprime p m ∧ n = p ^ a * m ^ 2

private lemma divisorSumUpTo_prime_lt {p : ℕ} (hp : Nat.Prime p) :
    ∀ k : ℕ, 1 ≤ k → k < p → divisorSumUpTo p k = 1 := by
  intro k hk1 hkp
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [divisorSumUpTo]
    · have hm1 : 1 ≤ m := by omega
      have hmp : m < p := by omega
      have hndvd : ¬ (m + 1 ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd (m + 1) hdvd with h1 | hp'
        · omega
        · omega
      rw [divisorSumUpTo, if_neg hndvd, Nat.zero_add]
      exact ih hm1 hmp

/-! ### 無条件・Zero-Sorry 検証定理群（オイラー形奇偶性・mod 4 合同・素数非完全性・偶数完全数基底・反証対偶） -/

/-- オイラーの奇数完全数標準形を満たす任意の自然数 n は必ず奇数である -/
theorem euler_form_is_odd {n : ℕ} (hE : EulerOddPerfectForm n) :
    n % 2 = 1 := by
  obtain ⟨p, a, m, _, hp4, _, hm2, _, rfl⟩ := hE
  have hp2 : p % 2 = 1 := by omega
  have hpow : ∀ k : ℕ, (p ^ k) % 2 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp2]
  have hm2sq : (m ^ 2) % 2 = 1 := by
    have : m ^ 2 = m * m := by ring
    rw [this, Nat.mul_mod, hm2]
  rw [Nat.mul_mod, hpow a, hm2sq]

/-- オイラーの奇数完全数標準形を満たす任意の自然数 n は必ず n ≡ 1 (mod 4) を満たす -/
theorem euler_form_mod_four_eq_one {n : ℕ} (hE : EulerOddPerfectForm n) :
    n % 4 = 1 := by
  obtain ⟨p, a, m, _, hp4, _, hm2, _, rfl⟩ := hE
  have hpow : ∀ k : ℕ, (p ^ k) % 4 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp4]
  have hm4 : (m ^ 2) % 4 = 1 := by
    obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    have hsq : m ^ 2 = 4 * (q ^ 2 + q) + 1 := by
      rw [hq]; ring
    omega
  rw [Nat.mul_mod, hpow a, hm4]

/-- 無条件定理：いかなる素数 p も完全数ではない（σ(p) = p + 1 ≠ 2p） -/
theorem prime_not_perfect {p : ℕ} (hp : Nat.Prime p) :
    ¬ IsPerfectNumber p := by
  intro ⟨_, hsig⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hps : (p - 1) + 1 = p := by omega
  have hsum : divisorSum p = p + 1 := by
    have hEq : divisorSumUpTo p p = divisorSumUpTo p ((p - 1) + 1) := by rw [hps]
    have hdiv : (p - 1) + 1 ∣ p := ⟨1, by omega⟩
    rw [divisorSum, hEq, divisorSumUpTo, if_pos hdiv, hps]
    rw [divisorSumUpTo_prime_lt hp (p - 1) (by omega) (by omega)]
  omega

/-- 最初の2つの偶数完全数 6（σ(6) = 12）および 28（σ(28) = 56）のカーネル計算検証 -/
theorem even_perfect_witnesses_6_and_28 :
    IsPerfectNumber 6 ∧ IsPerfectNumber 28 :=
  ⟨⟨by omega, by decide⟩, ⟨by omega, by decide⟩⟩

/-- 反証対偶：奇数の完全数が1つでも存在すれば奇数完全数非存在予想は偽である -/
theorem odd_perfect_witness_refutes_conjecture {n : ℕ} (hOdd : n % 2 = 1)
    (hPerf : IsPerfectNumber n) :
    ¬ KUTNoOddPerfectNumberProp := by
  intro hNo
  exact hNo n hOdd hPerf

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms euler_form_is_odd
#print axioms euler_form_mod_four_eq_one
#print axioms prime_not_perfect
#print axioms even_perfect_witnesses_6_and_28
#print axioms odd_perfect_witness_refutes_conjecture

end KUT.Math400.ID013
