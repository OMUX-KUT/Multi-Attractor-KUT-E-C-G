/-
  Module      : KUT.Math400.ID113.SociableNumbersScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID113 Infinitude and Periods of Sociable Numbers, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID113
  Slug        : infinitude-and-periods-of-sociable-numbers
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID113

/-- 純粋構造再帰による O(√n) 真約数和 σ*(n) 補助計算（k² > n で即時停止・カーネル完全簡約対応） -/
def sumPropDivUp (n k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if k * k ≤ n then
      let delta :=
        if n % k == 0 then
          if k == 1 then 1
          else if k * k == n then k
          else k + n / k
        else 0
      sumPropDivUp n (k + 1) fuel (acc + delta)
    else acc

/-- 自然数 n の真約数和 σ*(n)（カーネル decide 完全簡約対応） -/
def properDivSum (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else sumPropDivUp n 1 n 0

/-- k 回反復アリコット写像 (σ*)^k(n) -/
def aliquotIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => properDivSum (aliquotIter k n)

/-- 周期 k（最小周期 k ≥ 1）のアリコット閉路（k = 1: 完全数, k = 2: 友愛数, k ≥ 3: 真の社交数） -/
def IsSociableOfPeriod (k n : ℕ) : Prop :=
  1 ≤ k ∧ 1 ≤ n ∧ aliquotIter k n = n ∧ ∀ j : ℕ, 1 ≤ j → j < k → aliquotIter j n ≠ n

/--
  KUT-MATH-400-ID113 検証対象命題（無限性分岐）：真の社交数（周期 k ≥ 3）の無限性（Prop 定義のみ）
  任意の自然数 N に対して、周期 k ≥ 3 かつ代表元 n ≥ N の社交数が存在する。
-/
def KUTTrueSociableInfProp : Prop :=
  ∀ N : ℕ, ∃ k n : ℕ, 3 ≤ k ∧ N ≤ n ∧ IsSociableOfPeriod k n

/-! ### 無条件・Zero-Sorry 検証定理群（完全数6・28の周期1検証・友愛数220の周期2検証・真の社交数の非完全＆非友愛強制・厳密増大・反証対偶） -/

/-- 周期 k = 1 の基底具体検証：完全数 6 および 28 は最小周期 1 のアリコット閉路である -/
theorem perfect_6_and_28_are_period_one :
    IsSociableOfPeriod 1 6 ∧ IsSociableOfPeriod 1 28 := by
  unfold IsSociableOfPeriod
  refine ⟨⟨by decide, by decide, by decide, fun j hj hlt => by omega⟩,
          ⟨by decide, by decide, by decide, fun j hj hlt => by omega⟩⟩

/-- 周期 k = 2 の基底具体検証（ID111 接続）：220 は最小周期 2 のアリコット閉路（220 ↔ 284）である -/
theorem amicable_220_is_period_two :
    IsSociableOfPeriod 2 220 := by
  unfold IsSociableOfPeriod
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j hj hlt
  have hj1 : j = 1 := by omega
  subst hj1
  decide

/-- 周期 k ≥ 3 の任意の真の社交数 n は完全数（σ*(n) = n）でも友愛数（(σ*)²(n) = n）でもない -/
theorem true_sociable_not_perfect_or_amicable {k n : ℕ}
    (hk : 3 ≤ k) (hSoc : IsSociableOfPeriod k n) :
    properDivSum n ≠ n ∧ properDivSum (properDivSum n) ≠ n :=
  ⟨hSoc.2.2.2 1 (by decide) (by omega), hSoc.2.2.2 2 (by decide) (by omega)⟩

/-- 真の社交数の無限性予想が成立すれば、任意の N を厳密に超える（N < n）周期 k ≥ 3 の社交数が存在する -/
theorem true_sociable_inf_implies_strictly_larger
    (hInf : KUTTrueSociableInfProp) (N : ℕ) :
    ∃ k n : ℕ, 3 ≤ k ∧ N < n ∧ IsSociableOfPeriod k n := by
  obtain ⟨k, n, hk, hge, hSoc⟩ := hInf (N + 1)
  exact ⟨k, n, hk, by omega, hSoc⟩

/-- 反証対偶：周期 k ≥ 3 の真の社交数が有限上界 B 以下しか存在しなければ無限性予想は偽である -/
theorem finite_bound_refutes_true_sociable_inf {B : ℕ}
    (hBound : ∀ k n : ℕ, 3 ≤ k → IsSociableOfPeriod k n → n ≤ B) :
    ¬ KUTTrueSociableInfProp := by
  intro hInf
  obtain ⟨k, n, hk, hgt, hSoc⟩ := true_sociable_inf_implies_strictly_larger hInf B
  have hle := hBound k n hk hSoc
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms perfect_6_and_28_are_period_one
#print axioms amicable_220_is_period_two
#print axioms true_sociable_not_perfect_or_amicable
#print axioms true_sociable_inf_implies_strictly_larger
#print axioms finite_bound_refutes_true_sociable_inf

end KUT.Math400.ID113
