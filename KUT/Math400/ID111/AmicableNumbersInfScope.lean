/-
  Module      : KUT.Math400.ID111.AmicableNumbersInfScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID111 Infinitude of Amicable Numbers, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID111
  Slug        : infinitude-of-amicable-numbers
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID111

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

/-- 自然数 n の真約数和 σ*(n) = Σ_{d < n, d ∣ n} d（カーネル decide 完全簡約対応） -/
def properDivSum (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else sumPropDivUp n 1 n 0

/-- 友愛数対（a < b かつ σ*(a) = b かつ σ*(b) = a）の完全自然数定義 -/
def IsAmicablePair (a b : ℕ) : Prop :=
  a < b ∧ properDivSum a = b ∧ properDivSum b = a

/--
  KUT-MATH-400-ID111 検証対象命題：友愛数の無限性予想（Prop 定義のみ。公理化しない）
  任意の自然数 N に対して、N ≤ a となる友愛数対 (a, b) が存在する。
-/
def KUTAmicableNumbersInfProp : Prop :=
  ∀ N : ℕ, ∃ a b : ℕ, N ≤ a ∧ IsAmicablePair a b

/-! ### 無条件・Zero-Sorry 具体的算術検証定理群（最小2対(220,284)＆(1184,1210)カーネル検証・2周期不動点・厳密増大・非有界性・反証対偶） -/

/-- ピタゴラスの最小対 (220, 284) および Paganini の第 2 対 (1184, 1210) の厳密カーネル検証（純粋0公理） -/
theorem amicable_first_two_pairs_verified :
    IsAmicablePair 220 284 ∧ IsAmicablePair 1184 1210 := by
  unfold IsAmicablePair
  decide

/-- 友愛数対 (a, b) において a ≠ b かつ σ*(σ*(a)) = a（2-周期不動点）が無条件に成立する -/
theorem amicable_pair_is_two_cycle {a b : ℕ} (h : IsAmicablePair a b) :
    a ≠ b ∧ properDivSum (properDivSum a) = a := by
  refine ⟨by have := h.1; omega, ?_⟩
  rw [h.2.1, h.2.2]

/-- 無限性予想が成立すれば、任意の N に対して N < a を満たす友愛数対 (a, b) が存在する -/
theorem amicable_inf_implies_strictly_larger
    (hInf : KUTAmicableNumbersInfProp) (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ IsAmicablePair a b := by
  obtain ⟨a, b, hge, hAm⟩ := hInf (N + 1)
  exact ⟨a, b, by omega, hAm⟩

/-- 無限性予想の下では、友愛数対の小さい方の要素集合に有限の上界 B は存在しない -/
theorem amicable_inf_excludes_upper_bound
    (hInf : KUTAmicableNumbersInfProp) :
    ¬ ∃ B : ℕ, ∀ a b : ℕ, IsAmicablePair a b → a ≤ B := by
  intro ⟨B, hBound⟩
  obtain ⟨a, b, hgt, hAm⟩ := amicable_inf_implies_strictly_larger hInf B
  have hle := hBound a b hAm
  omega

/-- 反証対偶：すべての友愛数対 (a, b) が有限上界 a ≤ B 以下に尽きるなら友愛数無限性予想は偽である -/
theorem finite_bound_refutes_amicable_inf {B : ℕ}
    (hBound : ∀ a b : ℕ, IsAmicablePair a b → a ≤ B) :
    ¬ KUTAmicableNumbersInfProp :=
  fun hInf => amicable_inf_excludes_upper_bound hInf ⟨B, hBound⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms amicable_first_two_pairs_verified
#print axioms amicable_pair_is_two_cycle
#print axioms amicable_inf_implies_strictly_larger
#print axioms amicable_inf_excludes_upper_bound
#print axioms finite_bound_refutes_amicable_inf

end KUT.Math400.ID111
