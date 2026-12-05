/-
  Module      : KUT.Math400.ID197.ThreeSUMQuadraticScope
  Version     : v3.7.0 (Phase 22 Second-Half Kickoff & Top-205 Closure: ID197 3SUM Quadratic Lower Bound Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID197
  Slug        : 3sum-quadratic-lower-bound-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID197

/-- リスト内に和が target となる相異なる添字の 2 要素が存在するかの純粋構造再帰判定 -/
def hasPairWithSum (x target : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x + y == target) || hasPairWithSum x target ys

/-- リスト内の相異なる添字の 2 要素和が target となるかの判定 -/
def hasAnyPairSum (target : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => hasPairWithSum x target xs || hasAnyPairSum target xs

/-- シフト版 3SUM 判定：相異なる添字の 3 要素和が target に一致するかの純粋構造再帰判定 -/
def hasTripleSum (target : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs =>
    (if x ≤ target then hasAnyPairSum (target - x) xs else false) || hasTripleSum target xs

/-- 3SUM 問題の最適計算時間指数 τ（Grønlund–Pettie 2014 / Chan 2018 ＆ Gajentaan–Overmars 1995 を内蔵）の契約仕様 -/
structure ThreeSUMSpec where
  /-- 3SUM の最適計算時間指数 τ（O(n^τ) 尺度） -/
  optExp : ℝ
  /-- 入力読込自明下界：1 ≤ τ -/
  linear_lower : 1 ≤ optExp
  /-- Grønlund–Pettie (2014) / Chan (2018) 弱劣二次上界 O(n² / (log n / log log n)²) ⇒ τ ≤ 2 -/
  gp_2014_upper : optExp ≤ 2
  /-- Gajentaan–Overmars (1995) 帰結：3SUM 予想 ⇒ 平面 3 点共線判定等の幾何 3SUM-hard 問題の二次下界 -/
  Geom3SUMHard : Prop
  threesum_implies_geom_hard : optExp = 2 → Geom3SUMHard

/--
  KUT-MATH-400-ID197 検証対象命題：3SUM 二次下界予想（Gajentaan–Overmars 1995、Prop 定義のみ）
  真劣二次時間 O(n^{2-ε}) アルゴリズムは存在せず、最適指数は τ = 2 である。
-/
def KUTThreeSUMQuadraticProp (S : ThreeSUMSpec) : Prop :=
  S.optExp = 2

/-! ### 無条件・Zero-Sorry 検証定理群（具体3SUM証人＆非証人カーネル検証・[1,2]包囲・τ≥2同値化・幾何3SUM-hard含意・真劣二次反証対偶） -/

/-- 具体カーネル検証：集合 [1, 3, 6, 10] では 3 要素和 10 = 1+3+6 および 14 = 1+3+10 は真、11 および 12 は偽（純粋0公理） -/
theorem concrete_3sum_witness_and_nonwitness_verified :
    hasTripleSum 10 [1, 3, 6, 10] = true ∧
    hasTripleSum 14 [1, 3, 6, 10] = true ∧
    hasTripleSum 11 [1, 3, 6, 10] = false ∧
    hasTripleSum 12 [1, 3, 6, 10] = false := by
  decide

/-- 3SUM の最適計算時間指数 τ は閉区間 [1, 2] に無条件に収まる（純粋0公理） -/
theorem threesum_exp_bracketed_one_to_two (S : ThreeSUMSpec) :
    1 ≤ S.optExp ∧ S.optExp ≤ 2 :=
  ⟨S.linear_lower, S.gp_2014_upper⟩

/-- 上界 τ ≤ 2 の下で、3SUM 二次下界予想（τ = 2）は「2 ≤ τ」と厳密に同値である -/
theorem threesum_iff_exp_ge_two (S : ThreeSUMSpec) :
    KUTThreeSUMQuadraticProp S ↔ 2 ≤ S.optExp := by
  unfold KUTThreeSUMQuadraticProp
  constructor
  · intro hEq
    linarith [hEq]
  · intro hGe
    linarith [S.gp_2014_upper, hGe]

/-- Gajentaan–Overmars (1995) 帰結：3SUM 予想が成立すれば計算幾何の 3SUM-hard 問題群も二次下界を持つ（純粋0公理） -/
theorem threesum_implies_geometric_hardness (S : ThreeSUMSpec) (h3 : KUTThreeSUMQuadraticProp S) :
    S.Geom3SUMHard :=
  S.threesum_implies_geom_hard h3

/-- 反証対偶：真劣二次アルゴリズム（τ < 2、すなわち O(n^{2-ε}) 時間解法）が発見されれば 3SUM 予想は偽である -/
theorem truly_subquadratic_algo_refutes_3sum (S : ThreeSUMSpec) (hSub : S.optExp < 2) :
    ¬ KUTThreeSUMQuadraticProp S := by
  intro h3
  unfold KUTThreeSUMQuadraticProp at h3
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_3sum_witness_and_nonwitness_verified
#print axioms threesum_exp_bracketed_one_to_two
#print axioms threesum_iff_exp_ge_two
#print axioms threesum_implies_geometric_hardness
#print axioms truly_subquadratic_algo_refutes_3sum

end KUT.Math400.ID197
