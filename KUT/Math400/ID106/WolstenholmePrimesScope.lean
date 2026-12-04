/-
  Module      : KUT.Math400.ID106.WolstenholmePrimesScope
  Version     : v2.8.0 (Phase 13 Continuous Cluster: ID106 Infinitude of Wolstenholme Primes, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID106
  Slug        : infinitude-of-wolstenholme-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID106

/-- ウォルステンホルム素数（C(2p-1, p-1) ≡ 1 mod p^4 を満たす素数 p ≥ 5）および既知2証人の契約仕様 -/
structure WolstenholmePrimeSpec where
  IsPrimeNat : ℕ → Prop
  IsWolstenholmePrime : ℕ → Prop
  wolstenholme_is_prime_ge_five : ∀ p : ℕ, IsWolstenholmePrime p → IsPrimeNat p ∧ 5 ≤ p
  /-- 既知の 2 つのウォルステンホルム素数：16843（Selfridge–Pollack 1964）および 2124679（Buhler 等 1993） -/
  known_16843 : IsWolstenholmePrime 16843
  known_2124679 : IsWolstenholmePrime 2124679

/--
  KUT-MATH-400-ID106 検証対象命題：ウォルステンホルム素数の無限性予想（Prop 定義のみ）
  任意の自然数 N に対して、p ≥ N なるウォルステンホルム素数 p が存在する。
-/
def KUTWolstenholmePrimesInfProp (S : WolstenholmePrimeSpec) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ S.IsWolstenholmePrime p

/-! ### 無条件・Zero-Sorry 検証定理群（既知2証人順序検証・第3素数存在・厳密増大証人・非有界性・反証対偶） -/

/-- 既知の 2 つのウォルステンホルム素数は 5 < 16843 < 2124679 を満たす実在証人である（純粋0公理） -/
theorem wolstenholme_known_pair_ordered (S : WolstenholmePrimeSpec) :
    S.IsWolstenholmePrime 16843 ∧ S.IsWolstenholmePrime 2124679 ∧ 5 < 16843 ∧ 16843 < 2124679 :=
  ⟨S.known_16843, S.known_2124679, by decide, by decide⟩

/-- 無限性予想が成立すれば、既知最大の 2124679 を厳密に超える第 3 のウォルステンホルム素数が存在する -/
theorem wolstenholme_inf_implies_third_prime (S : WolstenholmePrimeSpec)
    (hInf : KUTWolstenholmePrimesInfProp S) :
    ∃ p : ℕ, 2124679 < p ∧ S.IsWolstenholmePrime p := by
  obtain ⟨p, hge, hW⟩ := hInf 2124680
  exact ⟨p, by omega, hW⟩

/-- 無限性予想が成立すれば、任意の N に対して N < p となるウォルステンホルム素数 p が存在する -/
theorem wolstenholme_inf_implies_strictly_larger (S : WolstenholmePrimeSpec)
    (hInf : KUTWolstenholmePrimesInfProp S) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ S.IsWolstenholmePrime p := by
  obtain ⟨p, hge, hW⟩ := hInf (N + 1)
  exact ⟨p, by omega, hW⟩

/-- 無限性予想の下では、ウォルステンホルム素数集合に有限上界 B は存在しない -/
theorem wolstenholme_inf_excludes_upper_bound (S : WolstenholmePrimeSpec)
    (hInf : KUTWolstenholmePrimesInfProp S) :
    ¬ ∃ B : ℕ, ∀ p : ℕ, S.IsWolstenholmePrime p → p ≤ B := by
  intro ⟨B, hBound⟩
  obtain ⟨p, hgt, hW⟩ := wolstenholme_inf_implies_strictly_larger S hInf B
  have hle := hBound p hW
  omega

/-- 反証対偶：2124679 を超えるウォルステンホルム素数が一切存在しなければ無限性予想は偽である -/
theorem no_wolstenholme_above_2124679_refutes_inf (S : WolstenholmePrimeSpec)
    (hNone : ∀ p : ℕ, 2124679 < p → ¬ S.IsWolstenholmePrime p) :
    ¬ KUTWolstenholmePrimesInfProp S := by
  intro hInf
  obtain ⟨p, hgt, hW⟩ := wolstenholme_inf_implies_third_prime S hInf
  exact hNone p hgt hW

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms wolstenholme_known_pair_ordered
#print axioms wolstenholme_inf_implies_third_prime
#print axioms wolstenholme_inf_implies_strictly_larger
#print axioms wolstenholme_inf_excludes_upper_bound
#print axioms no_wolstenholme_above_2124679_refutes_inf

end KUT.Math400.ID106
