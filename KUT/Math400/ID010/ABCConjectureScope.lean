/-
  Module      : KUT.Math400.ID010.ABCConjectureScope
  Version     : v1.7.0 (Phase 2 Cluster: ID010 abc Conjecture Consensus Verification, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID010
  Slug        : abc-conjecture-consensus-verification
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KUT.Math400.ID010

/-- 根基関数 rad(n)（相異なる素因数の積）の基本算術公理インターフェース仕様 -/
structure RadicalSpec where
  rad : ℕ → ℕ
  rad_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ rad n
  rad_le : ∀ n : ℕ, 1 ≤ n → rad n ≤ n
  rad_mul_le : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → rad (x * y) ≤ rad x * rad y
  rad_pow_le : ∀ x k : ℕ, 1 ≤ x → 1 ≤ k → rad (x ^ k) ≤ rad x

/--
  KUT-MATH-400-ID010 検証対象命題：Masser–Oesterlé の abc 予想（定数 K_ε 形式、Prop 定義のみ）
  任意の ε > 0 に対し定数 K > 0 が存在し、互いに素な正整数 a + b = c は c ≤ K · rad(abc)^{1+ε} を満たす。
-/
def KUTABCConjectureProp (R : RadicalSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (R.rad (a * b * c) : ℝ) ^ (1 + ε)

/-- 明示的弱 abc 不等式（指数 2 形式：c ≤ rad(abc)^2）の仕様 -/
def ExplicitABCExponentTwoProp (R : RadicalSpec) : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
    c ≤ (R.rad (a * b * c)) ^ 2

/-! ### 無条件・Zero-Sorry 検証定理群（根基乗法評価・指数単調性・明示的abc⇒漸近FLT） -/

/-- 任意の正整数 a, b, c ≥ 1 に対して rad(abc) ≤ abc -/
theorem radical_triple_le_product (R : RadicalSpec) {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    R.rad (a * b * c) ≤ a * b * c := by
  have hab : 1 ≤ a * b := Nat.mul_le_mul ha hb
  have habc : 1 ≤ a * b * c := Nat.mul_le_mul hab hc
  exact R.rad_le (a * b * c) habc

/-- 任意の正整数 x, y, z ≥ 1 と指数 n ≥ 1 に対して rad(x^n y^n z^n) ≤ x y z -/
theorem radical_fermat_powers_le_xyz (R : RadicalSpec) {x y z n : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hn : 1 ≤ n) :
    R.rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z := by
  have pow_ge_one : ∀ {u : ℕ}, 1 ≤ u → ∀ k : ℕ, 1 ≤ u ^ k := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      calc 1 = 1 * 1 := by simp
        _ ≤ u ^ k * u := Nat.mul_le_mul ih hu
  have hxn := pow_ge_one hx n
  have hyn := pow_ge_one hy n
  have hzn := pow_ge_one hz n
  have h1 := R.rad_mul_le (x ^ n * y ^ n) (z ^ n) (Nat.mul_le_mul hxn hyn) hzn
  have h2 := R.rad_mul_le (x ^ n) (y ^ n) hxn hyn
  have hrx := Nat.le_trans (R.rad_pow_le x n hx hn) (R.rad_le x hx)
  have hry := Nat.le_trans (R.rad_pow_le y n hy hn) (R.rad_le y hy)
  have hrz := Nat.le_trans (R.rad_pow_le z n hz hn) (R.rad_le z hz)
  have hxy : R.rad (x ^ n * y ^ n) ≤ x * y :=
    Nat.le_trans h2 (Nat.mul_le_mul hrx hry)
  exact Nat.le_trans h1 (Nat.mul_le_mul hxy hrz)

/-- 明示的弱 abc 不等式（c ≤ rad(abc)^2）の下で、指数 n ≥ 6 のフェルマー方程式は互いに素な正整数解を持たない -/
theorem explicit_abc_exp2_implies_fermat_ge_six (R : RadicalSpec)
    (hABC2 : ExplicitABCExponentTwoProp R)
    {x y z n : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hn : 6 ≤ n)
    (hcop : Nat.Coprime (x ^ n) (y ^ n)) (hFermat : x ^ n + y ^ n = z ^ n) :
    False := by
  have pow_mono : ∀ {u v : ℕ}, u ≤ v → ∀ k : ℕ, u ^ k ≤ v ^ k := by
    intro u v huv k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih huv
  have pow_ge_one : ∀ {u : ℕ}, 1 ≤ u → ∀ k : ℕ, 1 ≤ u ^ k := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      calc 1 = 1 * 1 := by simp
        _ ≤ u ^ k * u := Nat.mul_le_mul ih hu
  have hxn1 : 1 ≤ x ^ n := pow_ge_one hx n
  have hyn1 : 1 ≤ y ^ n := pow_ge_one hy n
  have hxz : x + 1 ≤ z := by
    by_contra hnot
    have hzx : z ≤ x := by omega
    have hzn_le : z ^ n ≤ x ^ n := pow_mono hzx n
    omega
  have hyz : y ≤ z := by
    by_contra hnot
    have hzy : z ≤ y := by omega
    have hzn_le : z ^ n ≤ y ^ n := pow_mono hzy n
    omega
  have hrad_xyz : R.rad (x ^ n * y ^ n * z ^ n) ≤ x * y * z :=
    radical_fermat_powers_le_xyz R hx hy hz (by omega)
  have hxyz_lt : x * y * z + 1 ≤ z ^ 3 := by
    have hmul1 : (x + 1) * y ≤ z * z := Nat.mul_le_mul hxz hyz
    have hmul2 : ((x + 1) * y) * z ≤ (z * z) * z := Nat.mul_le_mul_right z hmul1
    have hyz1 : 1 ≤ y * z := Nat.mul_le_mul hy hz
    have hexpand : ((x + 1) * y) * z = x * y * z + y * z := by ring
    have hz3 : (z * z) * z = z ^ 3 := by ring
    omega
  have hsq_le : (R.rad (x ^ n * y ^ n * z ^ n)) ^ 2 < z ^ 6 := by
    have hsq1 : (R.rad (x ^ n * y ^ n * z ^ n)) ^ 2 ≤ (x * y * z) ^ 2 :=
      pow_mono hrad_xyz 2
    have hsq2 : (x * y * z) ^ 2 < (x * y * z + 1) ^ 2 := by
      have hexp : (x * y * z + 1) ^ 2 = (x * y * z) ^ 2 + 2 * (x * y * z) + 1 := by ring
      omega
    have hsq3 : (x * y * z + 1) ^ 2 ≤ (z ^ 3) ^ 2 := pow_mono hxyz_lt 2
    have hz6 : (z ^ 3) ^ 2 = z ^ 6 := by ring
    omega
  have hz6_le_zn : z ^ 6 ≤ z ^ n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.pow_add]
    have hd1 : 1 ≤ z ^ d := pow_ge_one hz d
    calc z ^ 6 = z ^ 6 * 1 := (Nat.mul_one _).symm
      _ ≤ z ^ 6 * z ^ d := Nat.mul_le_mul_left (z ^ 6) hd1
  have habc_bound : z ^ n ≤ (R.rad (x ^ n * y ^ n * z ^ n)) ^ 2 :=
    hABC2 (x ^ n) (y ^ n) (z ^ n) hxn1 hyn1 hcop hFermat
  omega

/-- abc 上界の指数単調性：0 < ε₁ ≤ ε₂ のとき ε₁ での上界定数 K はそのまま ε₂ の上界定数を与える -/
theorem abc_bound_exponent_monotone {K r ε₁ ε₂ : ℝ}
    (hK : 0 < K) (hr : 1 ≤ r) (hε : ε₁ ≤ ε₂) :
    K * r ^ (1 + ε₁) ≤ K * r ^ (1 + ε₂) := by
  have hexp : 1 + ε₁ ≤ 1 + ε₂ := by linarith
  have hrpow : r ^ (1 + ε₁) ≤ r ^ (1 + ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hr hexp
  exact mul_le_mul_of_nonneg_left hrpow (le_of_lt hK)

/-- 反証対偶：ある ε > 0 に対しすべての K > 0 を破る互いに素な組 a + b = c が存在すれば abc 予想は偽 -/
theorem unbounded_quality_refutes_abc (R : RadicalSpec) {ε : ℝ} (hε : 0 < ε)
    (hUnb : ∀ K : ℝ, 0 < K → ∃ a b c : ℕ,
      1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
      K * (R.rad (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)) :
    ¬ KUTABCConjectureProp R := by
  intro hABC
  obtain ⟨K, hK, hBound⟩ := hABC ε hε
  obtain ⟨a, b, c, ha, hb, hcop, hsum, hlt⟩ := hUnb K hK
  have hle := hBound a b c ha hb hcop hsum
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms radical_triple_le_product
#print axioms radical_fermat_powers_le_xyz
#print axioms explicit_abc_exp2_implies_fermat_ge_six
#print axioms abc_bound_exponent_monotone
#print axioms unbounded_quality_refutes_abc

end KUT.Math400.ID010
