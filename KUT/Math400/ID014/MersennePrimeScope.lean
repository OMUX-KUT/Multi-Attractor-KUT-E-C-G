/-
  Module      : KUT.Math400.ID014.MersennePrimeScope
  Version     : v1.8.0 (Phase 3 Cluster: ID014 Infinitude of Mersenne Primes, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID014
  Slug        : infinitude-of-mersenne-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KUT.Math400.ID014

/-- メルセンヌ数 M_n = 2^n - 1 -/
def mersenneNumber (n : ℕ) : ℕ :=
  2 ^ n - 1

/-- メルセンヌ素数指数集合 { p ∈ ℕ | p は素数かつ 2^p - 1 が素数 } -/
def MersennePrimeExponents : Set ℕ :=
  { p : ℕ | Nat.Prime p ∧ Nat.Prime (mersenneNumber p) }

/--
  KUT-MATH-400-ID014 検証対象命題：メルセンヌ素数の無限性予想（Prop 定義のみ。公理化しない）
-/
def KUTMersennePrimesInfiniteProp : Prop :=
  MersennePrimeExponents.Infinite

private lemma pow_two_ge_one (n : ℕ) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

private lemma pow_two_strict_mono {a b : ℕ} (hab : a < b) : 2 ^ a < 2 ^ b := by
  have hab' : a + 1 ≤ b := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab'
  have h1 : 1 ≤ 2 ^ d := pow_two_ge_one d
  have h2 : 1 ≤ 2 ^ a := pow_two_ge_one a
  have hsplit : 2 ^ b = 2 ^ a * (2 * 2 ^ d) := by
    have : b = a + (1 + d) := by omega
    rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  nlinarith

/-! ### 無条件・Zero-Sorry 検証定理群（整除遺伝・合成指数排除・初期証人・M_11合成性・反証対偶） -/

/-- 基本整除遺伝定理：a ∣ b ならば (2^a - 1) ∣ (2^b - 1) -/
theorem mersenne_dvd_of_dvd {a b : ℕ} (hab : a ∣ b) :
    mersenneNumber a ∣ mersenneNumber b := by
  obtain ⟨k, rfl⟩ := hab
  unfold mersenneNumber
  induction k with
  | zero => simp
  | succ r ih =>
    have hexp : 2 ^ (a * (r + 1)) = 2 ^ (a * r) * 2 ^ a := by
      have : a * (r + 1) = a * r + a := by ring
      rw [this, Nat.pow_add]
    rw [hexp]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (pow_two_ge_one (a * r))
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (pow_two_ge_one a)
    have hsub : (1 + u) * (1 + v) - 1 = u * (1 + v) + v := by
      have hring : (1 + u) * (1 + v) = (u * (1 + v) + v) + 1 := by ring
      omega
    rw [hu, hv] at ih ⊢
    have hu1 : 1 + u - 1 = u := by omega
    have hv1 : 1 + v - 1 = v := by omega
    rw [hu1, hv1] at ih
    rw [hv1, hsub]
    exact dvd_add (dvd_mul_of_dvd_left ih (1 + v)) (dvd_refl v)

/-- 古典定理：指数 n が真の約数 a（2 ≤ a < n）を持つ合成数ならば M_n = 2^n - 1 は素数ではない -/
theorem mersenne_not_prime_of_proper_factor {a n : ℕ} (ha : 2 ≤ a) (han : a < n) (hdvd : a ∣ n) :
    ¬ Nat.Prime (mersenneNumber n) := by
  intro hP
  have hmdvd : mersenneNumber a ∣ mersenneNumber n := mersenne_dvd_of_dvd hdvd
  have ha_ge : 3 ≤ mersenneNumber a := by
    unfold mersenneNumber
    have h2 : 2 ^ 2 ≤ 2 ^ a := by
      by_cases h2a : 2 = a
      · subst h2a; exact le_refl _
      · exact le_of_lt (pow_two_strict_mono (by omega))
    omega
  have hlt : mersenneNumber a < mersenneNumber n := by
    unfold mersenneNumber
    have hp := pow_two_strict_mono han
    have h1 := pow_two_ge_one a
    omega
  rcases hP.eq_one_or_self_of_dvd (mersenneNumber a) hmdvd with h1 | h2
  · omega
  · omega

/-- 初期メルセンヌ素数 M_2 = 3, M_3 = 7, M_5 = 31, M_7 = 127 のカーネル計算検証 -/
theorem initial_mersenne_primes_witnesses :
    2 ∈ MersennePrimeExponents ∧ 3 ∈ MersennePrimeExponents ∧
    5 ∈ MersennePrimeExponents ∧ 7 ∈ MersennePrimeExponents :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
   ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- 最初の素数指数反例：p = 11 は素数だが M_11 = 2047 = 23 × 89 は合成数である -/
theorem mersenne_11_is_composite :
    Nat.Prime 11 ∧ ¬ Nat.Prime (mersenneNumber 11) := by
  refine ⟨by decide, ?_⟩
  intro hP
  have hval : mersenneNumber 11 = 2047 := by decide
  have hdvd : 23 ∣ mersenneNumber 11 := ⟨89, by omega⟩
  rcases hP.eq_one_or_self_of_dvd 23 hdvd with h1 | h2 <;> omega

/-- 反証対偶：メルセンヌ素数指数集合が有限であればメルセンヌ素数無限性予想は偽である -/
theorem finite_mersenne_exponents_refutes_conjecture (hFin : MersennePrimeExponents.Finite) :
    ¬ KUTMersennePrimesInfiniteProp := by
  intro hInf
  exact hInf hFin

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms mersenne_dvd_of_dvd
#print axioms mersenne_not_prime_of_proper_factor
#print axioms initial_mersenne_primes_witnesses
#print axioms mersenne_11_is_composite
#print axioms finite_mersenne_exponents_refutes_conjecture

end KUT.Math400.ID014
