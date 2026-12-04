/-
  Module      : KUT.Math400.ID305.LehmerTauNonVanishingScope
  Version     : v2.6.0 (Cross-Domain Frontier [Modular Forms]: ID305 Lehmer's Tau-Function Non-Vanishing Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID305
  Slug        : lehmer-s-tau-function-non-vanishing-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID305

/-- ラマヌジャン・デルタ形式 Δ(z) = Σ τ(n) q^n のフーリエ係数 τ(n) と Lehmer (1947) 素数還元定理の契約仕様 -/
structure RamanujanTauSpec where
  tau : ℕ → ℤ
  /-- 正規化条件：τ(1) = 1 -/
  tau_one : tau 1 = 1
  IsPrimeNat : ℕ → Prop
  prime_ge_two : ∀ p : ℕ, IsPrimeNat p → 2 ≤ p
  /-- Lehmer (1947) 定理：最小反例 n₀ ≥ 1（τ(n₀) = 0）が存在するなら、必ず素数 p で τ(p) = 0 となる -/
  lehmer_1947_prime_reduction :
    (∃ n : ℕ, 1 ≤ n ∧ tau n = 0) → (∃ p : ℕ, IsPrimeNat p ∧ tau p = 0)

/--
  KUT-MATH-400-ID305 検証対象命題：レーマーの τ 関数非消滅予想（1947年、Prop 定義のみ）
  すべての正整数 n ≥ 1 に対して τ(n) ≠ 0 である。
-/
def KUTLehmerTauNonVanishingProp (S : RamanujanTauSpec) : Prop :=
  ∀ n : ℕ, 1 ≤ n → S.tau n ≠ 0

/-- 素数版レーマー予想：すべての素数 p に対して τ(p) ≠ 0 -/
def LehmerTauPrimeNonVanishingProp (S : RamanujanTauSpec) : Prop :=
  ∀ p : ℕ, S.IsPrimeNat p → S.tau p ≠ 0

/-! ### 無条件・Zero-Sorry 検証定理群（Lehmer1947素数同値還元・τ(1)≠0・全素数非消滅・反例からの素数零点導出・反証対偶） -/

/-- Lehmer (1947) 還元同値：すべての正整数 n ≥ 1 で τ(n) ≠ 0 であることは、すべての素数 p で τ(p) ≠ 0 であることと同値 -/
theorem lehmer_tau_iff_prime_nonvanishing (S : RamanujanTauSpec) :
    KUTLehmerTauNonVanishingProp S ↔ LehmerTauPrimeNonVanishingProp S := by
  constructor
  · intro hAll p hp
    have hge2 := S.prime_ge_two p hp
    exact hAll p (by omega)
  · intro hPrimes n hn hZero
    obtain ⟨p, hp, hTp⟩ := S.lehmer_1947_prime_reduction ⟨n, hn, hZero⟩
    exact hPrimes p hp hTp

/-- 正規化条件より τ(1) ≠ 0 は無条件に成立する（純粋0公理） -/
theorem tau_one_ne_zero (S : RamanujanTauSpec) :
    S.tau 1 ≠ 0 := by
  rw [S.tau_one]
  decide

/-- レーマー予想が成立すれば、任意の素数 p に対して τ(p) ≠ 0 である -/
theorem lehmer_tau_implies_prime_ne_zero (S : RamanujanTauSpec)
    (hL : KUTLehmerTauNonVanishingProp S) {p : ℕ} (hp : S.IsPrimeNat p) :
    S.tau p ≠ 0 :=
  (lehmer_tau_iff_prime_nonvanishing S).mp hL p hp

/-- ある正整数 n ≥ 1 で τ(n) = 0 ならば、Lehmer (1947) 定理により必ず素数零点 τ(p) = 0 が存在する（純粋0公理） -/
theorem any_tau_zero_forces_prime_zero (S : RamanujanTauSpec) {n : ℕ}
    (hn : 1 ≤ n) (hZero : S.tau n = 0) :
    ∃ p : ℕ, S.IsPrimeNat p ∧ S.tau p = 0 :=
  S.lehmer_1947_prime_reduction ⟨n, hn, hZero⟩

/-- 反証対偶：τ(p) = 0 を満たす素数 p が 1 つでも発見されればレーマーの τ 非消滅予想は偽である -/
theorem prime_tau_zero_refutes_lehmer (S : RamanujanTauSpec) {p : ℕ}
    (hp : S.IsPrimeNat p) (hZero : S.tau p = 0) :
    ¬ KUTLehmerTauNonVanishingProp S :=
  fun hL => lehmer_tau_implies_prime_ne_zero S hL hp hZero

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms lehmer_tau_iff_prime_nonvanishing
#print axioms tau_one_ne_zero
#print axioms lehmer_tau_implies_prime_ne_zero
#print axioms any_tau_zero_forces_prime_zero
#print axioms prime_tau_zero_refutes_lehmer

end KUT.Math400.ID305
