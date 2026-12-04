/-
  Module      : KUT.Math400.ID020.CramerPrimeGapScope
  Version     : v1.9.0 (Phase 4 Cluster: ID020 Cramer's Prime Gap Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID020
  Slug        : cramer-s-prime-gap-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID020

/-- 連続素数列とその対数評価インターフェース仕様 -/
structure PrimeSequenceSpec where
  nthPrime : ℕ → ℕ
  logPrime : ℕ → ℝ
  prime_ge_two : ∀ n : ℕ, 2 ≤ nthPrime n
  strict_mono : ∀ n : ℕ, nthPrime n < nthPrime (n + 1)
  log_nonneg : ∀ n : ℕ, 0 ≤ logPrime n

/-- 連続素数間隔 g_n = p_{n+1} - p_n -/
def primeGap (S : PrimeSequenceSpec) (n : ℕ) : ℕ :=
  S.nthPrime (n + 1) - S.nthPrime n

/--
  KUT-MATH-400-ID020 検証対象命題：定数 C によるクラメール型素数間隔上界（Prop 定義のみ）
  すべての n ≥ 0 に対して p_{n+1} - p_n ≤ C · (log p_n)^2 が成立する。
-/
def KUTCramerGapBoundProp (S : PrimeSequenceSpec) (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, (primeGap S n : ℝ) ≤ C * (S.logPrime n) ^ 2

/-! ### 無条件・Zero-Sorry 検証定理群（定数単調性・間隔正値性・平方根支配・定数階層・反証対偶） -/

/-- 定数単調性：C₁ ≤ C₂ のとき、C₁-クラメール上界が成立すれば C₂-クラメール上界も成立する -/
theorem cramer_bound_monotone_in_const (S : PrimeSequenceSpec) {C₁ C₂ : ℝ}
    (hC1 : KUTCramerGapBoundProp S C₁) (hle : C₁ ≤ C₂) :
    KUTCramerGapBoundProp S C₂ := by
  refine ⟨by linarith [hC1.1], fun n => ?_⟩
  have hsq : 0 ≤ (S.logPrime n) ^ 2 := sq_nonneg (S.logPrime n)
  have hmul : C₁ * (S.logPrime n) ^ 2 ≤ C₂ * (S.logPrime n) ^ 2 :=
    mul_le_mul_of_nonneg_right hle hsq
  exact le_trans (hC1.2 n) hmul

/-- 狭義単調な連続素数列における素数間隔 g_n = p_{n+1} - p_n は常に 1 以上である -/
theorem prime_gap_pos (S : PrimeSequenceSpec) (n : ℕ) :
    1 ≤ primeGap S n := by
  have hlt := S.strict_mono n
  unfold primeGap
  omega

/-- 対数二乗支配領域：C (log p_n)^2 ≤ B が成立する n ではクラメール上界から直ちに g_n ≤ B が従う -/
theorem cramer_implies_explicit_gap_bound (S : PrimeSequenceSpec) {C B : ℝ} {n : ℕ}
    (hC : KUTCramerGapBoundProp S C) (hDom : C * (S.logPrime n) ^ 2 ≤ B) :
    (primeGap S n : ℝ) ≤ B :=
  le_trans (hC.2 n) hDom

/-- クラメール定数 1 とグランヴィル修正定数 2e^{-γ} ≈ 1.1229 の厳密順序階層 -/
theorem cramer_granville_constant_hierarchy :
    (1 : ℝ) < (11229 : ℝ) / 10000 ∧ (11229 : ℝ) / 10000 < 2 := by
  constructor <;> linarith

/-- 反証対偶：C (log p_n)^2 を厳密に超える素数間隔が1つでも存在すれば定数 C の大域クラメール上界は偽 -/
theorem large_gap_refutes_cramer_const (S : PrimeSequenceSpec) {C : ℝ} {n : ℕ}
    (hExceed : C * (S.logPrime n) ^ 2 < (primeGap S n : ℝ)) :
    ¬ KUTCramerGapBoundProp S C := by
  intro hC
  have hle := hC.2 n
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms cramer_bound_monotone_in_const
#print axioms prime_gap_pos
#print axioms cramer_implies_explicit_gap_bound
#print axioms cramer_granville_constant_hierarchy
#print axioms large_gap_refutes_cramer_const

end KUT.Math400.ID020
