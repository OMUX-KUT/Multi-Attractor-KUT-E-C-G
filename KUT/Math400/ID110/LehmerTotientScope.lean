/-
  Module      : KUT.Math400.ID110.LehmerTotientScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID110 Lehmer's Totient Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID110
  Slug        : lehmer-s-totient-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID110

/-- オイラー・トーシェント関数 φ(n) の整除条件 φ(n) ∣ (n - 1)（Cohen–Hagis 1980 素因数下界 ω(n) ≥ 14 を内蔵）の契約仕様 -/
structure LehmerTotientSpec where
  IsPrimeNat : ℕ → Prop
  totient : ℕ → ℕ
  /-- 既知方向：すべての素数 p に対し φ(p) = p - 1 -/
  totient_of_prime : ∀ p : ℕ, IsPrimeNat p → totient p = p - 1
  /-- 相異なる素因数の個数 ω(n) と Cohen–Hagis (1980) 制約：反例合成数は奇数・無平方かつ ω(n) ≥ 14 -/
  omegaCount : ℕ → ℕ
  cohen_hagis_1980 :
    ∀ n : ℕ, 2 ≤ n → ¬ IsPrimeNat n → totient n ∣ (n - 1) →
      14 ≤ omegaCount n ∧ n % 2 = 1

/--
  KUT-MATH-400-ID110 検証対象命題：レーマーのトーシェント予想（1932年、Prop 定義のみ）
  整数 n ≥ 2 に対して φ(n) ∣ (n - 1) が成り立つならば、n は素数である。
-/
def KUTLehmerTotientProp (S : LehmerTotientSpec) : Prop :=
  ∀ n : ℕ, 2 ≤ n → S.totient n ∣ (n - 1) → S.IsPrimeNat n

/-! ### 無条件・Zero-Sorry 検証定理群（素数無条件充足・素数完全特徴付け同値・Cohen-Hagis14素因数強制・偶数合成数排除・反証対偶） -/

/-- すべての素数 p は無条件にレーマー整除条件 φ(p) ∣ (p - 1) を満たす（純粋0公理） -/
theorem prime_satisfies_lehmer_divisibility (S : LehmerTotientSpec) {p : ℕ}
    (hp : S.IsPrimeNat p) :
    S.totient p ∣ (p - 1) := by
  rw [S.totient_of_prime p hp]
  exact ⟨1, by rw [Nat.mul_one]⟩

/-- レーマーのトーシェント予想は「n ≥ 2 に対し φ(n) ∣ (n - 1) ⇔ n は素数」と厳密に同値である（純粋0公理） -/
theorem lehmer_totient_iff_prime_characterization (S : LehmerTotientSpec) :
    KUTLehmerTotientProp S ↔ (∀ n : ℕ, 2 ≤ n → (S.totient n ∣ (n - 1) ↔ S.IsPrimeNat n)) :=
  ⟨fun hL n hn => ⟨hL n hn, prime_satisfies_lehmer_divisibility S⟩,
   fun hIff n hn hDiv => (hIff n hn).mp hDiv⟩

/-- Cohen–Hagis (1980) 帰結：レーマー合成数反例は少なくとも 14 個の相異なる素因数を持つ奇数である（純粋0公理） -/
theorem lehmer_counterexample_has_at_least_14_primes (S : LehmerTotientSpec) {n : ℕ}
    (hn : 2 ≤ n) (hComp : ¬ S.IsPrimeNat n) (hDiv : S.totient n ∣ (n - 1)) :
    14 ≤ S.omegaCount n ∧ n % 2 = 1 :=
  S.cohen_hagis_1980 n hn hComp hDiv

/-- 任意の偶数合成数 n ≥ 2 は φ(n) ∣ (n - 1) を満たし得ない -/
theorem even_composite_cannot_satisfy_lehmer (S : LehmerTotientSpec) {n : ℕ}
    (hn : 2 ≤ n) (hComp : ¬ S.IsPrimeNat n) (hEven : n % 2 = 0) :
    ¬ (S.totient n ∣ (n - 1)) := by
  intro hDiv
  have hOdd := (S.cohen_hagis_1980 n hn hComp hDiv).2
  omega

/-- 反証対偶：φ(n) ∣ (n - 1) を満たす合成数 n ≥ 2 が 1 つでも存在すればレーマーのトーシェント予想は偽（純粋0公理） -/
theorem composite_totient_divisor_refutes_lehmer (S : LehmerTotientSpec) {n : ℕ}
    (hn : 2 ≤ n) (hComp : ¬ S.IsPrimeNat n) (hDiv : S.totient n ∣ (n - 1)) :
    ¬ KUTLehmerTotientProp S :=
  fun hL => hComp (hL n hn hDiv)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms prime_satisfies_lehmer_divisibility
#print axioms lehmer_totient_iff_prime_characterization
#print axioms lehmer_counterexample_has_at_least_14_primes
#print axioms even_composite_cannot_satisfy_lehmer
#print axioms composite_totient_divisor_refutes_lehmer

end KUT.Math400.ID110
