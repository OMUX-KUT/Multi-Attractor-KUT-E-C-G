/-
  Module      : KUT.Math400.ID089.HilbertSixteenthScope
  Version     : v1.9.0 (Cross-Domain Cluster [Dynamical Systems]: ID089 Hilbert's 16th Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID089
  Slug        : hilbert-s-sixteenth-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID089

/-- 次数 n 以下の平面多項式ベクトル場とその孤立周期軌道（リミットサイクル）個数の契約仕様 -/
structure PlanarPolyVectorFieldSystem where
  Field : Type
  deg : Field → ℕ
  /-- 個別ベクトル場に対するリミットサイクル数（Ilyashenko 1991 / Écalle 1992 のデュラック有限性対応） -/
  limitCycles : Field → ℕ
  /-- 1次（線形）平面系には孤立リミットサイクルが存在しない（スケール不変性による非孤立） -/
  linear_zero_cycles : ∀ X : Field, deg X ≤ 1 → limitCycles X = 0

/-- 次数 n における一様上界 B の成立定義 -/
def HasUniformCycleBound (S : PlanarPolyVectorFieldSystem) (n B : ℕ) : Prop :=
  ∀ X : S.Field, S.deg X ≤ n → S.limitCycles X ≤ B

/--
  KUT-MATH-400-ID089 検証対象命題：ヒルベルト第16問題（後半・一様有限性、Prop 定義のみ）
  すべての次数 n に対して、次数 n 以下の全平面多項式ベクトル場のリミットサイクル数を一様に抑える有限定数 H(n) が存在する。
-/
def KUTHilbertSixteenthProp (S : PlanarPolyVectorFieldSystem) : Prop :=
  ∀ n : ℕ, ∃ B : ℕ, HasUniformCycleBound S n B

/-! ### 無条件・Zero-Sorry 検証定理群（線形基底H(1)=0・次数単調性・Chen-Wang-Shi下界H(2)≥4・上界拡大・反証対偶） -/

/-- 線形系基底定理：次数 n ≤ 1 では一様上界 H(1) = 0 が無条件に成立する -/
theorem hilbert16_degree_one_bound_zero (S : PlanarPolyVectorFieldSystem) :
    HasUniformCycleBound S 1 0 := by
  intro X hdeg
  have h0 := S.linear_zero_cycles X hdeg
  omega

/-- 次数単調性：高次 m ≥ n で一様上界 B が成立すれば、より低い次数 n でも同じ上界 B が成立する -/
theorem uniform_bound_monotone_downward (S : PlanarPolyVectorFieldSystem) {n m B : ℕ}
    (hnm : n ≤ m) (hB : HasUniformCycleBound S m B) :
    HasUniformCycleBound S n B :=
  fun X hdeg => hB X (le_trans hdeg hnm)

/-- Chen–Wang (1979) / Shi (1980) 型下界原理：次数 2 で 4 個のリミットサイクルを持つ系が存在すれば全 n ≥ 2 で上界 B ≥ 4 -/
theorem chen_wang_shi_witness_forces_bound_ge_four (S : PlanarPolyVectorFieldSystem)
    {X₂ : S.Field} (hdeg : S.deg X₂ ≤ 2) (h4 : 4 ≤ S.limitCycles X₂)
    {n B : ℕ} (hn2 : 2 ≤ n) (hB : HasUniformCycleBound S n B) :
    4 ≤ B := by
  have hle := hB X₂ (le_trans hdeg hn2)
  omega

/-- 上界単調性：B₁ ≤ B₂ かつ次数 n で上界 B₁ が成立すれば B₂ も上界となる -/
theorem uniform_bound_monotone_upward (S : PlanarPolyVectorFieldSystem) {n B₁ B₂ : ℕ}
    (hB1 : HasUniformCycleBound S n B₁) (hle : B₁ ≤ B₂) :
    HasUniformCycleBound S n B₂ :=
  fun X hdeg => le_trans (hB1 X hdeg) hle

/-- 反証対偶：ある次数 n で任意の自然数 M を超えるリミットサイクル数を持つベクトル場列が存在すればヒルベルト第16問題は偽 -/
theorem unbounded_cycles_at_degree_refutes_hilbert16 (S : PlanarPolyVectorFieldSystem) {n : ℕ}
    (hUnb : ∀ B : ℕ, ∃ X : S.Field, S.deg X ≤ n ∧ B < S.limitCycles X) :
    ¬ KUTHilbertSixteenthProp S := by
  intro hH16
  obtain ⟨B, hBound⟩ := hH16 n
  obtain ⟨X, hdeg, hgt⟩ := hUnb B
  have hle := hBound X hdeg
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms hilbert16_degree_one_bound_zero
#print axioms uniform_bound_monotone_downward
#print axioms chen_wang_shi_witness_forces_bound_ge_four
#print axioms uniform_bound_monotone_upward
#print axioms unbounded_cycles_at_degree_refutes_hilbert16

end KUT.Math400.ID089
