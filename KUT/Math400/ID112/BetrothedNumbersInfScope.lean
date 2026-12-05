/-
  Module      : KUT.Math400.ID112.BetrothedNumbersInfScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID112 Infinitude of Betrothed Numbers, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID112
  Slug        : infinitude-of-betrothed-numbers
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID112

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

/-- 婚約数（準友愛数）対（a < b かつ σ*(a) = b + 1 かつ σ*(b) = a + 1）の完全自然数定義 -/
def IsBetrothedPair (a b : ℕ) : Prop :=
  a < b ∧ properDivSum a = b + 1 ∧ properDivSum b = a + 1

/--
  KUT-MATH-400-ID112 検証対象命題：婚約数（準友愛数）の無限性予想（Prop 定義のみ）
  任意の自然数 N に対して、N ≤ a となる婚約数対 (a, b) が存在する。
-/
def KUTBetrothedNumbersInfProp : Prop :=
  ∀ N : ℕ, ∃ a b : ℕ, N ≤ a ∧ IsBetrothedPair a b

/-! ### 無条件・Zero-Sorry 具体的算術検証定理群（最小2対(48,75)＆(140,195)カーネル検証・全約数和等式・厳密増大・非有界性・反証対偶） -/

/-- 最小の 2 つの婚約数対 (48, 75) および (140, 195) の厳密カーネル検証（純粋0公理） -/
theorem betrothed_first_two_pairs_verified :
    IsBetrothedPair 48 75 ∧ IsBetrothedPair 140 195 := by
  unfold IsBetrothedPair
  decide

/-- 任意の婚約数対 (a, b) は全約数和 σ(a) = σ*(a) + a = a + b + 1 = σ*(b) + b = σ(b) を満たす -/
theorem betrothed_equal_total_divisor_sum {a b : ℕ} (h : IsBetrothedPair a b) :
    properDivSum a + a = a + b + 1 ∧ properDivSum b + b = a + b + 1 := by
  have h1 := h.2.1
  have h2 := h.2.2
  constructor <;> omega

/-- 無限性予想が成立すれば、任意の N に対して N < a を満たす婚約数対 (a, b) が存在する -/
theorem betrothed_inf_implies_strictly_larger
    (hInf : KUTBetrothedNumbersInfProp) (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ IsBetrothedPair a b := by
  obtain ⟨a, b, hge, hB⟩ := hInf (N + 1)
  exact ⟨a, b, by omega, hB⟩

/-- 無限性予想の下では、婚約数対の小さい方の要素集合に有限の上界 B は存在しない -/
theorem betrothed_inf_excludes_upper_bound
    (hInf : KUTBetrothedNumbersInfProp) :
    ¬ ∃ B : ℕ, ∀ a b : ℕ, IsBetrothedPair a b → a ≤ B := by
  intro ⟨B, hBound⟩
  obtain ⟨a, b, hgt, hB⟩ := betrothed_inf_implies_strictly_larger hInf B
  have hle := hBound a b hB
  omega

/-- 反証対偶：すべての婚約数対 (a, b) が有限上界 a ≤ B 以下に尽きるなら婚約数無限性予想は偽である -/
theorem finite_bound_refutes_betrothed_inf {B : ℕ}
    (hBound : ∀ a b : ℕ, IsBetrothedPair a b → a ≤ B) :
    ¬ KUTBetrothedNumbersInfProp :=
  fun hInf => betrothed_inf_excludes_upper_bound hInf ⟨B, hBound⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms betrothed_first_two_pairs_verified
#print axioms betrothed_equal_total_divisor_sum
#print axioms betrothed_inf_implies_strictly_larger
#print axioms betrothed_inf_excludes_upper_bound
#print axioms finite_bound_refutes_betrothed_inf

end KUT.Math400.ID112
