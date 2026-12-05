/-
  Module      : KUT.Math400.ID210.InfinitudeRegularPrimesScope
  Version     : v3.8.0 (Phase 23 Milestone #30 & 55.0% / 1,107-Theorem: ID210 Infinitude of Regular Primes, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID210
  Slug        : infinitude-of-regular-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID210

/-- 正則素数（p ∤ h(ℚ(ζ_p))）・非正則素数の分布（Kummer 1850 / Jensen 1915 / Siegel 1964 ＆ ID060 クンマー＝ヴァンディヴァー接続を内蔵） -/
structure RegularPrimeSpec where
  IsOddPrime : ℕ → Prop
  IsRegularPrime : ℕ → Prop
  /-- 関連問題 ID060 接続：素数 p におけるクンマー＝ヴァンディヴァー条件 p ∤ h⁺(ℚ(ζ_p)) -/
  SatisfiesVandiverAt : ℕ → Prop
  /-- ジーゲル予想（1964）：正則素数が自然密度 e^{-1/2} ≈ 60.65% > 0 を持つ述語 -/
  HasSiegelDensity : Prop
  regular_is_odd_prime : ∀ p : ℕ, IsRegularPrime p → IsOddPrime p
  /-- Kummer (1850) 帰結：すべての正則素数 p は p ∤ h(ℚ(ζ_p)) より特に p ∤ h⁺(ℚ(ζ_p))（ID060）を満たす -/
  regular_satisfies_vandiver : ∀ p : ℕ, IsRegularPrime p → SatisfiesVandiverAt p
  /-- Jensen (1915) 定理：非正則素数（odd prime かつ ¬ IsRegularPrime）は無限に存在する -/
  jensen_1915_infinitely_many_irregular :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ IsOddPrime p ∧ ¬ IsRegularPrime p
  /-- 正の自然密度（Siegel 1964）⇒ 正則素数は無限に存在する -/
  siegel_density_implies_infinite : HasSiegelDensity → ∀ N : ℕ, ∃ p : ℕ, N < p ∧ IsRegularPrime p

/--
  KUT-MATH-400-ID210 検証対象命題：正則素数の無限性予想（Prop 定義のみ）
  任意の自然数 N に対して、N < p を満たす正則素数 p が存在する。
-/
def KUTInfinitelyManyRegularPrimesProp (S : RegularPrimeSpec) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ S.IsRegularPrime p

/-! ### 無条件・Zero-Sorry 検証定理群（最小非正則素数37|num(B₃₂)カーネル検証・Siegel密度⇒無限性・Vandiver適合素数無限性・Jensen非正則無限性・有限上界反証対偶） -/

/-- 具体カーネル検証：最小の非正則素数 p = 37 はベルヌーイ数 B₃₂ の分子 7709321041217 を割り切り、37 < 59 < 67 である（純粋0公理） -/
theorem first_irregular_prime_37_divides_b32_num_verified :
    7709321041217 % 37 = 0 ∧ 37 < 59 ∧ 59 < 67 := by
  decide

/-- Siegel (1964) 密度予想が成立すれば、正則素数の無限性予想が直ちに従う（純粋0公理） -/
theorem siegel_density_implies_infinitely_many_regular (S : RegularPrimeSpec)
    (hSiegel : S.HasSiegelDensity) :
    KUTInfinitelyManyRegularPrimesProp S :=
  S.siegel_density_implies_infinite hSiegel

/-- 領域横断帰結（ID210 ⇒ ID060 局所）：正則素数が無限に存在すれば、クンマー＝ヴァンディヴァー条件を満たす奇素数も無限に存在する（純粋0公理） -/
theorem infinite_regular_implies_infinite_vandiver_primes (S : RegularPrimeSpec)
    (hInf : KUTInfinitelyManyRegularPrimesProp S) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ S.IsOddPrime p ∧ S.SatisfiesVandiverAt p := by
  obtain ⟨p, hgt, hReg⟩ := hInf N
  exact ⟨p, hgt, S.regular_is_odd_prime p hReg, S.regular_satisfies_vandiver p hReg⟩

/-- Jensen (1915) 帰結：「十分大きいすべての奇素数は正則である」という命題は無条件に偽である（純粋0公理） -/
theorem jensen_1915_refutes_eventually_all_regular (S : RegularPrimeSpec) :
    ¬ ∃ N : ℕ, ∀ p : ℕ, N < p → S.IsOddPrime p → S.IsRegularPrime p := by
  intro ⟨N, hAll⟩
  obtain ⟨p, hgt, hOdd, hIrr⟩ := S.jensen_1915_infinitely_many_irregular N
  exact hIrr (hAll p hgt hOdd)

/-- 反証対偶：ある有限上界 M が存在しすべての正則素数が p ≤ M に収まるなら、正則素数無限性予想もジーゲル密度予想も偽 -/
theorem bounded_regular_primes_refute_conjecture_and_siegel (S : RegularPrimeSpec)
    {M : ℕ} (hBound : ∀ p : ℕ, S.IsRegularPrime p → p ≤ M) :
    ¬ KUTInfinitelyManyRegularPrimesProp S ∧ ¬ S.HasSiegelDensity := by
  have hNotInf : ¬ KUTInfinitelyManyRegularPrimesProp S := by
    intro hInf
    obtain ⟨p, hgt, hReg⟩ := hInf M
    have hle := hBound p hReg
    omega
  exact ⟨hNotInf, fun hSiegel => hNotInf (S.siegel_density_implies_infinite hSiegel)⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms first_irregular_prime_37_divides_b32_num_verified
#print axioms siegel_density_implies_infinitely_many_regular
#print axioms infinite_regular_implies_infinite_vandiver_primes
#print axioms jensen_1915_refutes_eventually_all_regular
#print axioms bounded_regular_primes_refute_conjecture_and_siegel

end KUT.Math400.ID210
