/-
  Module      : KUT.Math400.ID016.LandauFourthScope
  Version     : v1.8.1 (Phase 3 Cluster: ID016 Landau's Fourth Problem, Zero-Sorry Fix)
  Archive ID  : KUT-MATH-400-ID016
  Slug        : landau-s-fourth-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxRecDepth 200000

namespace KUT.Math400.ID016

/-- ランダウ第4問題の対象集合 { n ∈ ℕ | n^2 + 1 が素数 } -/
def LandauFourthSet : Set ℕ :=
  { n : ℕ | Nat.Prime (n ^ 2 + 1) }

/--
  KUT-MATH-400-ID016 検証対象命題：ランダウの第4問題（Prop 定義のみ。公理化しない）
  n^2 + 1 が素数となる自然数 n が無限個存在する。
-/
def KUTLandauFourthProp : Prop :=
  LandauFourthSet.Infinite

/-- 関連問題 No. 17 ブニャコフスキー予想の2次多項式族仕様（x^2 + c, c ≥ 1, 固定素因数なし） -/
def BunyakovskyQuadraticProp : Prop :=
  ∀ c : ℕ, 1 ≤ c →
    (∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p ∣ n ^ 2 + c)) →
    { n : ℕ | Nat.Prime (n ^ 2 + c) }.Infinite

/-! ### 無条件・Zero-Sorry 検証定理群（固定素因数不在・奇数排除・mod 4 合同・初期証人・ブニャコフスキー還元） -/

/-- n^2 + 1 にはすべての自然数値を割り切る固定素因数が存在しない（n = 0 で値 1） -/
theorem landau_poly_no_fixed_prime_divisor (p : ℕ) (hp : Nat.Prime p) :
    ∃ n : ℕ, ¬ (p ∣ n ^ 2 + 1) := by
  refine ⟨0, ?_⟩
  intro hdvd
  have h1 : p ∣ 1 := by simpa using hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h1
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- 2 以上の任意の奇数 n に対して n^2 + 1 は 4 より大きい偶数となり素数ではない -/
theorem odd_ge_two_sq_plus_one_composite {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    ¬ Nat.Prime (n ^ 2 + 1) := by
  intro hP
  obtain ⟨q, hq⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
  have h2dvd : 2 ∣ n ^ 2 + 1 := by
    refine ⟨2 * q ^ 2 + 2 * q + 1, ?_⟩
    rw [hq]; ring
  have hsq : 4 ≤ n * n := Nat.mul_le_mul hn hn
  have hpow : n ^ 2 = n * n := by ring
  have hgt : 2 < n ^ 2 + 1 := by omega
  rcases hP.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega

/-- n ≥ 2 で n^2 + 1 が素数ならば、n は偶数であり n^2 + 1 ≡ 1 (mod 4) を満たす -/
theorem landau_prime_ge_two_mod_four_eq_one {n : ℕ} (hn : 2 ≤ n) (hP : Nat.Prime (n ^ 2 + 1)) :
    n % 2 = 0 ∧ (n ^ 2 + 1) % 4 = 1 := by
  have heven : n % 2 = 0 := by
    by_contra hne
    have hodd : n % 2 = 1 := by omega
    exact odd_ge_two_sq_plus_one_composite hn hodd hP
  obtain ⟨q, hq⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
  have h4 : n ^ 2 + 1 = 4 * q ^ 2 + 1 := by rw [hq]; ring
  exact ⟨heven, by omega⟩

/-- 初期ランダウ第4問題素数証人（n = 1, 2, 4, 6, 10 → 2, 5, 17, 37, 101）のカーネル検証 -/
theorem initial_landau_fourth_witnesses :
    1 ∈ LandauFourthSet ∧ 2 ∈ LandauFourthSet ∧ 4 ∈ LandauFourthSet ∧
    6 ∈ LandauFourthSet ∧ 10 ∈ LandauFourthSet :=
  ⟨by dsimp [LandauFourthSet]; decide,
   by dsimp [LandauFourthSet]; decide,
   by dsimp [LandauFourthSet]; decide,
   by dsimp [LandauFourthSet]; decide,
   by dsimp [LandauFourthSet]; decide⟩

/-- ブニャコフスキー予想（No. 17）の2次多項式版が成立すればランダウの第4問題（No. 16）が直ちに従う -/
theorem bunyakovsky_quadratic_implies_landau_fourth (hB : BunyakovskyQuadraticProp) :
    KUTLandauFourthProp :=
  hB 1 (le_refl 1) landau_poly_no_fixed_prime_divisor

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms landau_poly_no_fixed_prime_divisor
#print axioms odd_ge_two_sq_plus_one_composite
#print axioms landau_prime_ge_two_mod_four_eq_one
#print axioms initial_landau_fourth_witnesses
#print axioms bunyakovsky_quadratic_implies_landau_fourth

end KUT.Math400.ID016
