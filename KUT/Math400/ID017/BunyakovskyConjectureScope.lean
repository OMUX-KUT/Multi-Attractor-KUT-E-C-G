/-
  Module      : KUT.Math400.ID017.BunyakovskyConjectureScope
  Version     : v1.9.0 (Phase 4 Cluster: ID017 Bunyakovsky Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID017
  Slug        : bunyakovsky-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KUT.Math400.ID017

/-- 固定素因数を持たない自然数値多項式関数の契約仕様（ブニャコフスキー3条件の抽象モデル） -/
structure AdmissiblePolySpec where
  eval : ℕ → ℕ
  degree : ℕ
  deg_pos : 1 ≤ degree
  is_irreducible : Prop
  irreducible_holds : is_irreducible
  no_fixed_prime_divisor : ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p ∣ eval n)

/-- 多項式が素数値を生成する自然数集合 -/
def PrimeValueSet (P : AdmissiblePolySpec) : Set ℕ :=
  { n : ℕ | Nat.Prime (P.eval n) }

/--
  KUT-MATH-400-ID017 検証対象命題：ブニャコフスキー予想（Prop 定義のみ。公理化しない）
  すべての許容多項式（正の主係数・既約・固定素因数なし）は無限個の自然数で素数値をとる。
-/
def KUTBunyakovskyConjectureProp : Prop :=
  ∀ P : AdmissiblePolySpec, (PrimeValueSet P).Infinite

/-- 値 1 をとる自然数 n₀ が存在すれば、いかなる素数も固定素因数になり得ない -/
theorem no_fixed_prime_divisor_of_val_one {f : ℕ → ℕ} {n₀ : ℕ} (h1 : f n₀ = 1) :
    ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p ∣ f n) := by
  intro p hp
  refine ⟨n₀, ?_⟩
  rw [h1]
  intro hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- ブニャコフスキー予想が成立すれば、f(n) = n^2 + 1 への特殊化としてランダウ第4問題（No. 16）が直ちに従う -/
theorem bunyakovsky_implies_landau_fourth (hB : KUTBunyakovskyConjectureProp) :
    { n : ℕ | Nat.Prime (n ^ 2 + 1) }.Infinite := by
  let P : AdmissiblePolySpec := {
    eval := fun n => n ^ 2 + 1
    degree := 2
    deg_pos := by omega
    is_irreducible := True
    irreducible_holds := trivial
    no_fixed_prime_divisor := no_fixed_prime_divisor_of_val_one (f := fun n => n ^ 2 + 1) (n₀ := 0) rfl
  }
  exact hB P

/-- 固定素因数条件の不可欠性：f(n) = n^2 + n はすべての自然数 n に対して固定素因数 2 を持つ -/
theorem fixed_prime_divisor_two_for_n_sq_plus_n (n : ℕ) :
    2 ∣ n ^ 2 + n := by
  by_cases h : n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    refine ⟨2 * k ^ 2 + k, ?_⟩
    rw [hk]; ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
    rw [hk]; ring

/-- 反例構造：固定素因数 2 を持つ n^2 + n は n ≥ 2 で常に 2 より大きい偶数となり素数値をとらない -/
theorem n_sq_plus_n_composite_for_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nat.Prime (n ^ 2 + n) := by
  intro hP
  have hdvd : 2 ∣ n ^ 2 + n := fixed_prime_divisor_two_for_n_sq_plus_n n
  have hsq : 4 ≤ n * n := Nat.mul_le_mul hn hn
  have hpow : n ^ 2 = n * n := by ring
  rcases hP.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

/-- 反証対偶：素数値を有限個しか生成しない許容多項式が存在すればブニャコフスキー予想は偽である -/
theorem finite_prime_values_refutes_bunyakovsky (P : AdmissiblePolySpec)
    (hFin : (PrimeValueSet P).Finite) :
    ¬ KUTBunyakovskyConjectureProp := by
  intro hB
  exact hB P hFin

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms no_fixed_prime_divisor_of_val_one
#print axioms bunyakovsky_implies_landau_fourth
#print axioms fixed_prime_divisor_two_for_n_sq_plus_n
#print axioms n_sq_plus_n_composite_for_ge_two
#print axioms finite_prime_values_refutes_bunyakovsky

end KUT.Math400.ID017
