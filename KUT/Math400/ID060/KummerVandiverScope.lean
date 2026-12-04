/-
  Module      : KUT.Math400.ID060.KummerVandiverScope
  Version     : v2.5.0 (Phase 10 Continuous Cluster: ID060 Kummer-Vandiver Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID060
  Slug        : kummer-vandiver-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID060

/-- 奇素数 p に対する円分体 ℚ(ζ_p) の類数分解 h_p = h_p^+ · h_p^-（Kummer 分解）の契約仕様 -/
structure CyclotomicClassNumberSpec where
  IsOddPrime : ℕ → Prop
  /-- 最大実部分体 ℚ(ζ_p)^+ の類数 h_p^+ -/
  hPlus : ℕ → ℕ
  /-- 相対類数 h_p^- -/
  hMinus : ℕ → ℕ
  /-- 円分体 ℚ(ζ_p) の全類数 h_p -/
  hTotal : ℕ → ℕ
  /-- Kummer の積分解公式：h_p = h_p^+ · h_p^- -/
  hTotal_eq_mul : ∀ p : ℕ, IsOddPrime p → hTotal p = hPlus p * hMinus p
  /-- 素数のユークリッド補題：p ∣ a * b ⇒ p ∣ a ∨ p ∣ b -/
  prime_dvd_mul : ∀ p a b : ℕ, IsOddPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b

/-- 正則素数（regular prime）の定義：p ∤ h_p -/
def IsRegularPrime (S : CyclotomicClassNumberSpec) (p : ℕ) : Prop :=
  S.IsOddPrime p ∧ ¬ (p ∣ S.hTotal p)

/--
  KUT-MATH-400-ID060 検証対象命題：クンマー・ヴァンディヴァー予想（Prop 定義のみ）
  すべての奇素数 p に対して、p は最大実部分体 ℚ(ζ_p)^+ の類数 h_p^+ を割り切らない（p ∤ h_p^+）。
-/
def KUTKummerVandiverProp (S : CyclotomicClassNumberSpec) : Prop :=
  ∀ p : ℕ, S.IsOddPrime p → ¬ (p ∣ S.hPlus p)

/-! ### 無条件・Zero-Sorry 検証定理群（正則素数充足・正則性判定・非正則素数h^-割切強制・対偶同値・反証対偶、全5定理純粋0公理） -/

/-- 任意の正則素数 p は無条件にクンマー・ヴァンディヴァー条件 p ∤ h_p^+ を満たす（純粋0公理） -/
theorem regular_prime_satisfies_vandiver (S : CyclotomicClassNumberSpec) {p : ℕ}
    (hReg : IsRegularPrime S p) :
    ¬ (p ∣ S.hPlus p) := by
  intro hDiv
  obtain ⟨k, hk⟩ := hDiv
  have hTot : p ∣ S.hTotal p := by
    rw [S.hTotal_eq_mul p hReg.1]
    exact ⟨k * S.hMinus p, by rw [hk, Nat.mul_assoc]⟩
  exact hReg.2 hTot

/-- ヴァンディヴァー予想の下で、奇素数 p が相対類数 h_p^- を割らないならば p は正則素数である（純粋0公理） -/
theorem vandiver_with_nondiv_hminus_gives_regular (S : CyclotomicClassNumberSpec)
    (hKV : KUTKummerVandiverProp S) {p : ℕ} (hp : S.IsOddPrime p)
    (hNotMin : ¬ (p ∣ S.hMinus p)) :
    IsRegularPrime S p := by
  refine ⟨hp, ?_⟩
  intro hTot
  rw [S.hTotal_eq_mul p hp] at hTot
  rcases S.prime_dvd_mul p (S.hPlus p) (S.hMinus p) hp hTot with hP | hM
  · exact hKV p hp hP
  · exact hNotMin hM

/-- ヴァンディヴァー予想の下では、すべての非正則奇素数（p ∣ h_p）は必ず相対類数 h_p^- を割り切る（純粋0公理） -/
theorem vandiver_implies_irregular_divides_hminus (S : CyclotomicClassNumberSpec)
    (hKV : KUTKummerVandiverProp S) {p : ℕ} (hp : S.IsOddPrime p)
    (hIrreg : p ∣ S.hTotal p) :
    p ∣ S.hMinus p := by
  rw [S.hTotal_eq_mul p hp] at hIrreg
  rcases S.prime_dvd_mul p (S.hPlus p) (S.hMinus p) hp hIrreg with hP | hM
  · exact absurd hP (hKV p hp)
  · exact hM

/-- ヴァンディヴァー予想は「h_p^+ を割り切る自然数 p は奇素数ではない」と対偶同値である（純粋0公理） -/
theorem vandiver_iff_dvd_hplus_not_odd_prime (S : CyclotomicClassNumberSpec) :
    KUTKummerVandiverProp S ↔ (∀ p : ℕ, p ∣ S.hPlus p → ¬ S.IsOddPrime p) :=
  ⟨fun hKV p hDiv hp => hKV p hp hDiv, fun h p hp hDiv => h p hDiv hp⟩

/-- 反証対偶：p ∣ h_p^+ を満たす奇素数 p が1つでも存在すればクンマー・ヴァンディヴァー予想は偽である（純粋0公理） -/
theorem odd_prime_dividing_hplus_refutes_vandiver (S : CyclotomicClassNumberSpec)
    {p : ℕ} (hp : S.IsOddPrime p) (hDiv : p ∣ S.hPlus p) :
    ¬ KUTKummerVandiverProp S :=
  fun hKV => hKV p hp hDiv

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms regular_prime_satisfies_vandiver
#print axioms vandiver_with_nondiv_hminus_gives_regular
#print axioms vandiver_implies_irregular_divides_hminus
#print axioms vandiver_iff_dvd_hplus_not_odd_prime
#print axioms odd_prime_dividing_hplus_refutes_vandiver

end KUT.Math400.ID060
