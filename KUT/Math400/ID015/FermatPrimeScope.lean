/-
  Module      : KUT.Math400.ID015.FermatPrimeScope
  Version     : v1.8.1 (Phase 3 Cluster: ID015 Finitude of Fermat Primes, Zero-Sorry Fix)
  Archive ID  : KUT-MATH-400-ID015
  Slug        : finitude-of-fermat-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxRecDepth 200000

namespace KUT.Math400.ID015

/-- フェルマー数 F_n = 2^(2^n) + 1 -/
def fermatNumber (n : ℕ) : ℕ :=
  2 ^ (2 ^ n) + 1

/-- フェルマー素数添字集合 { n ∈ ℕ | F_n が素数 } -/
def FermatPrimeIndices : Set ℕ :=
  { n : ℕ | Nat.Prime (fermatNumber n) }

/--
  KUT-MATH-400-ID015 検証対象命題：フェルマー素数の有限性予想（Prop 定義のみ。公理化しない）
-/
def KUTFermatPrimesFiniteProp : Prop :=
  FermatPrimeIndices.Finite

private lemma pow_two_ge_one (n : ℕ) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-! ### 無条件・Zero-Sorry 検証定理群（奇偶下界・ゴールドバッハ整除恒等式・互いに素・初期4素数・オイラー1732年F_5反証） -/

/-- すべてのフェルマー数 F_n は 3 以上の奇数である -/
theorem fermat_odd_and_ge_three (n : ℕ) :
    3 ≤ fermatNumber n ∧ fermatNumber n % 2 = 1 := by
  unfold fermatNumber
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (pow_two_ge_one n)
  have hsplit : 2 ^ (2 ^ n) = 2 * 2 ^ t := by
    rw [ht, Nat.pow_add, Nat.pow_one]
  have ht1 : 1 ≤ 2 ^ t := pow_two_ge_one t
  omega

/-- ゴールドバッハの整除補題（1730年）：m < n ならば F_m ∣ (F_n - 2) -/
theorem fermat_goldbach_dvd {m n : ℕ} (hmn : m < n) :
    fermatNumber m ∣ fermatNumber n - 2 := by
  have haux : ∀ (x k : ℕ), 1 ≤ x → 1 ≤ k → (x + 1) ∣ (x ^ (2 ^ k) - 1) := by
    intro x k hx hk
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hx
        refine ⟨y, ?_⟩
        rw [hy]
        have hring : (1 + y) ^ (2 ^ 1) = (1 + y + 1) * y + 1 := by ring
        rw [hring]
        exact Nat.add_sub_cancel _ 1
      · have hr1 : 1 ≤ r := by omega
        have hprev := ih hr1
        have hpow_ge : 1 ≤ x ^ (2 ^ r) := by
          have gen : ∀ t : ℕ, 1 ≤ x ^ t := by
            intro t
            induction t with
            | zero => simp
            | succ t iht => rw [Nat.pow_succ]; exact Nat.mul_le_mul iht hx
          exact gen (2 ^ r)
        have hstep : x ^ (2 ^ (r + 1)) - 1 = (x ^ (2 ^ r) - 1) * (x ^ (2 ^ r) + 1) := by
          have hexp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
          rw [hexp, Nat.pow_add]
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hpow_ge
          rw [hu]
          have hring : (1 + u) * (1 + u) = u * (1 + u + 1) + 1 := by ring
          have hu1 : 1 + u - 1 = u := by omega
          rw [hring, hu1]
          exact Nat.add_sub_cancel _ 1
        rw [hstep]
        exact dvd_mul_of_dvd_left hprev _
  have hmn' : m + 1 ≤ n := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn'
  have hpow_eq : 2 ^ (2 ^ n) = (2 ^ (2 ^ m)) ^ (2 ^ (d + 1)) := by
    have hn_eq : n = m + (d + 1) := by omega
    rw [hn_eq, Nat.pow_add, Nat.pow_mul]
  have hsub : fermatNumber n - 2 = (2 ^ (2 ^ m)) ^ (2 ^ (d + 1)) - 1 := by
    have hge := (fermat_odd_and_ge_three n).1
    unfold fermatNumber at hge ⊢
    rw [hpow_eq] at hge ⊢
    omega
  rw [hsub]
  exact haux (2 ^ (2 ^ m)) (d + 1) (pow_two_ge_one (2 ^ m)) (by omega)

/-- ゴールドバッハの定理（1730年）：相異なる任意のフェルマー数 F_m, F_n（m < n）は互いに素である -/
theorem fermat_pairwise_coprime {m n : ℕ} (hmn : m < n) :
    Nat.Coprime (fermatNumber m) (fermatNumber n) := by
  set d := Nat.gcd (fermatNumber m) (fermatNumber n)
  have hdm : d ∣ fermatNumber m := Nat.gcd_dvd_left _ _
  have hdn : d ∣ fermatNumber n := Nat.gcd_dvd_right _ _
  have hdsub : d ∣ fermatNumber n - 2 := dvd_trans hdm (fermat_goldbach_dvd hmn)
  obtain ⟨a, ha⟩ := hdsub
  obtain ⟨b, hb⟩ := hdn
  have hfn3 : 3 ≤ fermatNumber n := (fermat_odd_and_ge_three n).1
  have hfm_odd : fermatNumber m % 2 = 1 := (fermat_odd_and_ge_three m).2
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at ha
    omega
  have hda_le_db : d * a ≤ d * b := by omega
  have hab : a ≤ b := by
    by_contra hgt
    have hba : b + 1 ≤ a := by omega
    have hmul : d * (b + 1) ≤ d * a := Nat.mul_le_mul_left d hba
    have hring : d * (b + 1) = d * b + d := by ring
    omega
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have hdc : d * c = 2 := by
    have hmul : d * b = d * a + d * c := by rw [hc]; ring
    omega
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0] at hdc
    omega
  change d = 1
  by_contra hne1
  have hd2_or : d = 2 ∨ 3 ≤ d := by omega
  rcases hd2_or with hd2 | hd3
  · rw [hd2] at hdm
    obtain ⟨q, hq⟩ := hdm
    omega
  · have h3 : 3 * 1 ≤ d * c := Nat.mul_le_mul hd3 hc_pos
    omega

/-- 初期フェルマー素数 F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257 のカーネル計算検証 -/
theorem initial_fermat_primes_0_to_3 :
    0 ∈ FermatPrimeIndices ∧ 1 ∈ FermatPrimeIndices ∧
    2 ∈ FermatPrimeIndices ∧ 3 ∈ FermatPrimeIndices :=
  ⟨by dsimp [FermatPrimeIndices]; decide,
   by dsimp [FermatPrimeIndices]; decide,
   by dsimp [FermatPrimeIndices]; decide,
   by dsimp [FermatPrimeIndices]; decide⟩

/-- オイラー（1732年）の反証定理：F_5 = 4294967297 = 641 × 6700417 は素数ではない -/
theorem euler_1732_fermat_5_composite :
    5 ∉ FermatPrimeIndices := by
  intro hP
  have h5 : fermatNumber 5 = 641 * 6700417 := by norm_num [fermatNumber]
  have hdvd : 641 ∣ fermatNumber 5 := ⟨6700417, h5⟩
  rcases hP.eq_one_or_self_of_dvd 641 hdvd with h1 | h2 <;> omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms fermat_odd_and_ge_three
#print axioms fermat_goldbach_dvd
#print axioms fermat_pairwise_coprime
#print axioms initial_fermat_primes_0_to_3
#print axioms euler_1732_fermat_5_composite

end KUT.Math400.ID015
