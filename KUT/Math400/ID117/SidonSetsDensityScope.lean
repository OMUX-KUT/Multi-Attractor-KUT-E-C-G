/-
  Module      : KUT.Math400.ID117.SidonSetsDensityScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID117 Asymptotic Density of Sidon Sets, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID117
  Slug        : asymptotic-density-of-sidon-sets
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID117

/-- 自作の自然数リスト所属判定（API非依存・純粋カーネル計算用） -/
def natMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || natMem x ys

/-- リスト要素 x と後続リストとの和リスト生成（シドン集合具体検証用） -/
def pairSumsFrom (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => (x + y) :: pairSumsFrom x ys

/-- リスト内の全無順序対和 {a + b | a ≤ b} の列挙 -/
def allUnorderedPairSums : List ℕ → List ℕ
  | [] => []
  | x :: xs => pairSumsFrom x (x :: xs) ++ allUnorderedPairSums xs

/-- リストに重複要素が存在しない判定 -/
def listNoDup : List ℕ → Bool
  | [] => true
  | x :: xs => !(natMem x xs) && listNoDup xs

/-- {1, …, N} 内の最大シドン集合（B₂ 集合）サイズ F₂(N) 契約仕様（Erdős–Turán 1941 / Lindström 1969 上界を内蔵） -/
structure SidonDensitySpec where
  /-- 最大シドン集合サイズ F₂(N) -/
  maxSidonSize : ℕ → ℝ
  /-- √N および N^{1/4} の正値尺度 -/
  sqrtN : ℕ → ℝ
  fourthRootN : ℕ → ℝ
  sqrt_pos : ∀ N : ℕ, 1 ≤ N → 0 < sqrtN N
  fourthRoot_pos : ∀ N : ℕ, 1 ≤ N → 0 < fourthRootN N
  /-- Erdős–Turán (1941) / Lindström (1969) 無条件上界：F₂(N) ≤ √N + N^{1/4} + 1 -/
  lindstrom_upper : ∀ N : ℕ, 1 ≤ N → maxSidonSize N ≤ sqrtN N + fourthRootN N + 1

/--
  KUT-MATH-400-ID117 検証対象命題（Erdős $500 強誤差予想）：シドン集合最大サイズの定数誤差上界（Prop 定義のみ）
  ある絶対定数 C > 0 が存在し、すべての N ≥ 1 に対して F₂(N) ≤ √N + C が成立する。
-/
def KUTSidonConstErrorProp (S : SidonDensitySpec) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → S.maxSidonSize N ≤ S.sqrtN N + C

/-! ### 無条件・Zero-Sorry 検証定理群（具体シドン集合[1,2,5,10,12]カーネル検証・Lindström誤差評価・強予想誤差有界性・定数上方単調性・反証対偶） -/

/-- 具体シドン集合検証：{1, 2, 5, 10, 12} ⊆ [1, 12]（サイズ 5）の 15 個の無順序対和はすべて相異なる（純粋0公理） -/
theorem concrete_sidon_set_size_5_in_12_verified :
    listNoDup (allUnorderedPairSums [1, 2, 5, 10, 12]) = true := by
  decide

/-- Lindström (1969) 上界より、すべての N ≥ 1 で過剰項 F₂(N) - √N は N^{1/4} + 1 以下である -/
theorem lindstrom_excess_bound (S : SidonDensitySpec) {N : ℕ} (hN : 1 ≤ N) :
    S.maxSidonSize N - S.sqrtN N ≤ S.fourthRootN N + 1 := by
  linarith [S.lindstrom_upper N hN]

/-- Erdős 定数誤差予想が成立すれば、過剰項 F₂(N) - √N は全 N ≥ 1 にわたりある定数 C > 0 で一様上界される -/
theorem sidon_const_error_bounds_excess (S : SidonDensitySpec)
    (hE : KUTSidonConstErrorProp S) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → S.maxSidonSize N - S.sqrtN N ≤ C := by
  obtain ⟨C, hC, hB⟩ := hE
  exact ⟨C, hC, fun N hN => by linarith [hB N hN]⟩

/-- 誤差定数 C の上方単調性：有効定数 C が存在すれば C + 1 も有効な一様誤差定数である -/
theorem sidon_const_error_scales_up (S : SidonDensitySpec) {C : ℝ}
    (hC : 0 < C) (hB : ∀ N : ℕ, 1 ≤ N → S.maxSidonSize N ≤ S.sqrtN N + C) :
    ∀ N : ℕ, 1 ≤ N → S.maxSidonSize N ≤ S.sqrtN N + (C + 1) :=
  fun N hN => by linarith [hB N hN]

/-- 反証対偶：過剰項 F₂(N) - √N が任意に大きく発散する列が存在すれば Erdős の定数誤差予想は偽である -/
theorem unbounded_excess_refutes_sidon_const_error (S : SidonDensitySpec)
    (hUnb : ∀ C : ℝ, 0 < C → ∃ N : ℕ, 1 ≤ N ∧ S.sqrtN N + C < S.maxSidonSize N) :
    ¬ KUTSidonConstErrorProp S := by
  intro ⟨C, hC, hB⟩
  obtain ⟨N, hN, hgt⟩ := hUnb C hC
  have hle := hB N hN
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_sidon_set_size_5_in_12_verified
#print axioms lindstrom_excess_bound
#print axioms sidon_const_error_bounds_excess
#print axioms sidon_const_error_scales_up
#print axioms unbounded_excess_refutes_sidon_const_error

end KUT.Math400.ID117
