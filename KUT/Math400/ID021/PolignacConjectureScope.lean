/-
  Module      : KUT.Math400.ID021.PolignacConjectureScope
  Version     : v1.9.0 (Phase 4 Cluster: ID021 Polignac's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID021
  Slug        : polignac-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

set_option maxRecDepth 200000

namespace KUT.Math400.ID021

/-- 連続する2素数の差がちょうど 2k である述語（p と p+2k が素数で、開区間 (p, p+2k) に素数なし） -/
def IsConsecutivePrimeGap (k p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2 * k) ∧ ∀ q : ℕ, p < q → q < p + 2 * k → ¬ Nat.Prime q

/-- 連続素数差 2k を実現する素数集合 -/
def ConsecutiveGapSet (k : ℕ) : Set ℕ :=
  { p : ℕ | IsConsecutivePrimeGap k p }

/--
  KUT-MATH-400-ID021 検証対象命題：ポリニャック予想（連続素数差版、Prop 定義のみ）
  すべての正整数 k ≥ 1 に対して、連続素数差がちょうど 2k となる素数が無限個存在する。
-/
def KUTPolignacConjectureProp : Prop :=
  ∀ k : ℕ, 1 ≤ k → (ConsecutiveGapSet k).Infinite

/-! ### 無条件・Zero-Sorry 検証定理群（奇数双子素数連続性・双子素数還元・Polymath8b包含・初期証人・反証対偶） -/

/-- p ≥ 3 かつ p, p+2 がともに素数ならば、中間の p+1 は 4 以上の偶数となり必ず連続素数対である -/
theorem odd_twin_prime_is_consecutive {p : ℕ} (hp3 : 3 ≤ p)
    (hp : Nat.Prime p) (hp2 : Nat.Prime (p + 2)) :
    IsConsecutivePrimeGap 1 p := by
  refine ⟨hp, hp2, fun q hlo hhi hqPrime => ?_⟩
  have hq_eq : q = p + 1 := by omega
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega
  have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hqPrime.eq_one_or_self_of_dvd 2 h2q with h1 | h2 <;> omega

/-- ポリニャック予想（連続素数版）が成立すれば、k = 1 の特殊化として双子素数予想が直ちに従う -/
theorem polignac_implies_twin_prime_set (hPol : KUTPolignacConjectureProp) :
    { p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2) }.Infinite := by
  have h1 := hPol 1 (le_refl 1)
  refine h1.mono ?_
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

/-- ポリニャック予想が成立すれば、Polymath8b の有界連続素数間隔（2k ≤ 246）が直ちに従う -/
theorem polignac_implies_polymath8b_consecutive (hPol : KUTPolignacConjectureProp) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ 246 ∧ (ConsecutiveGapSet k).Infinite :=
  ⟨1, le_refl 1, by omega, hPol 1 (le_refl 1)⟩

/-- 連続素数差の初期証人：差 2 は (3, 5)、差 4 は (7, 11)、差 6 は (23, 29) -/
theorem initial_polignac_consecutive_witnesses :
    IsConsecutivePrimeGap 1 3 ∧ IsConsecutivePrimeGap 2 7 ∧ IsConsecutivePrimeGap 3 23 := by
  refine ⟨?_, ?_, ?_⟩
  · exact odd_twin_prime_is_consecutive (by omega) (by decide) (by decide)
  · refine ⟨by decide, by decide, fun q hlo hhi => ?_⟩
    have hcases : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  · refine ⟨by decide, by decide, fun q hlo hhi => ?_⟩
    have hcases : q = 24 ∨ q = 25 ∨ q = 26 ∨ q = 27 ∨ q = 28 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- 反証対偶：ある正整数 k ≥ 1 に対して連続素数差 2k の出現が有限回ならばポリニャック予想は偽である -/
theorem finite_gap_class_refutes_polignac {k : ℕ} (hk : 1 ≤ k)
    (hFin : (ConsecutiveGapSet k).Finite) :
    ¬ KUTPolignacConjectureProp := by
  intro hPol
  exact hPol k hk hFin

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms odd_twin_prime_is_consecutive
#print axioms polignac_implies_twin_prime_set
#print axioms polignac_implies_polymath8b_consecutive
#print axioms initial_polignac_consecutive_witnesses
#print axioms finite_gap_class_refutes_polignac

end KUT.Math400.ID021
