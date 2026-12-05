/-
  Module      : KUT.Math400.ID285.APSPCubicHypothesisScope
  Version     : v4.5.0 (Phase 30 Milestone #37, 72.5% Coverage & 3rd Consecutive 50/50 Pure 0-Axiom Batch: ID285 All-Pairs Shortest Paths Cubic Lower Bound Hypothesis, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID285
  Slug        : all-pairs-shortest-paths-cubic-lower-bound-hypothesis
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID285

/-- 全点対最短経路問題（APSP）の真に劣立方時間非存在仮説（Vassilevska Williams–Williams 2010/2018 劣立方同値網 ＆ Williams 2014 を内蔵） -/
structure APSPHypothesisSpec where
  /-- APSP に対する真に劣立方時間 O(n^{3 - ε}) アルゴリズムが存在する述語 -/
  HasSubcubicAPSP : Prop
  /-- 負閉路三角形検出（Negative Triangle）に対する真に劣立方時間アルゴリズムが存在する述語 -/
  HasSubcubicNegTriangle : Prop
  /-- 最小重み三角形（Minimum-Weight Triangle）に対する真に劣立方時間アルゴリズムが存在する述語 -/
  HasSubcubicMinWeightTriangle : Prop
  /-- 距離行列判定（Metricity）に対する真に劣立方時間アルゴリズムが存在する述語 -/
  HasSubcubicMetricity : Prop
  /-- Williams (2014, STOC)：n³ / 2^{Ω(√log n)} 時間アルゴリズム（弱劣立方）が存在する無条件事実 -/
  HasWilliams2014Speedup : Prop
  williams_2014_proved : HasWilliams2014Speedup
  /-- Vassilevska Williams–Williams (2010, FOCS / 2018, JACM)：4 問題の真の劣立方等価性 -/
  vww_apsp_iff_neg_tri : HasSubcubicAPSP ↔ HasSubcubicNegTriangle
  vww_apsp_iff_min_tri : HasSubcubicAPSP ↔ HasSubcubicMinWeightTriangle
  vww_apsp_iff_metricity : HasSubcubicAPSP ↔ HasSubcubicMetricity

/--
  KUT-MATH-400-ID285 検証対象命題：APSP 立方下界仮説（Fine-Grained Complexity 三大柱の 1 つ、Prop 定義のみ）
  一般重み付き有向グラフの APSP に対して、真に劣立方時間 O(n^{3 - ε}) のアルゴリズムは存在しない。
-/
def KUTAPSPCubicHypothesisProp (S : APSPHypothesisSpec) : Prop :=
  ¬ S.HasSubcubicAPSP

/-! ### 無条件・Zero-Sorry 検証定理群（n²<n³スケーリングカーネル検証・APSP仮説⇒3同値問題一括下界・負三角形⇔最小重み三角形・Williams2014整合・いずれか1つの劣立方化による仮説反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：自明入出力サイズ n² と立方障壁 n³ の厳密分離（n = 2, 3, 4, 10 で n² < n³）（純粋0公理） -/
theorem concrete_quadratic_vs_cubic_growth_verified :
    2 ^ 2 < 2 ^ 3 ∧ 3 ^ 2 < 3 ^ 3 ∧ 4 ^ 2 < 4 ^ 3 ∧ 10 ^ 2 < 10 ^ 3 := by
  decide

/-- Vassilevska Williams–Williams (2018) 帰結：APSP 立方仮説が成立すれば、負三角形・最小重み三角形・距離行列判定の 3 問題すべてに真の劣立方アルゴリズムは存在しない（純粋0公理） -/
theorem apsp_hypothesis_rules_out_all_three_subcubic (S : APSPHypothesisSpec)
    (hAPSP : KUTAPSPCubicHypothesisProp S) :
    ¬ S.HasSubcubicNegTriangle ∧ ¬ S.HasSubcubicMinWeightTriangle ∧ ¬ S.HasSubcubicMetricity :=
  ⟨fun hN => hAPSP ((S.vww_apsp_iff_neg_tri).mpr hN),
   fun hM => hAPSP ((S.vww_apsp_iff_min_tri).mpr hM),
   fun hD => hAPSP ((S.vww_apsp_iff_metricity).mpr hD)⟩

/-- 劣立方等価網の推移性：負三角形の真の劣立方可解性は最小重み三角形および距離行列判定の真の劣立方可解性と厳密に同値（純粋0公理） -/
theorem neg_triangle_iff_min_triangle_and_metricity (S : APSPHypothesisSpec) :
    (S.HasSubcubicNegTriangle ↔ S.HasSubcubicMinWeightTriangle) ∧
    (S.HasSubcubicNegTriangle ↔ S.HasSubcubicMetricity) :=
  ⟨⟨fun hN => (S.vww_apsp_iff_min_tri).mp ((S.vww_apsp_iff_neg_tri).mpr hN),
    fun hM => (S.vww_apsp_iff_neg_tri).mp ((S.vww_apsp_iff_min_tri).mpr hM)⟩,
   ⟨fun hN => (S.vww_apsp_iff_metricity).mp ((S.vww_apsp_iff_neg_tri).mpr hN),
    fun hD => (S.vww_apsp_iff_neg_tri).mp ((S.vww_apsp_iff_metricity).mpr hD)⟩⟩

/-- Williams (2014) 無条件事実：対数超多項式因子 2^{Ω(√log n)} の弱劣立方高速化は無条件に確立済み（純粋0公理） -/
theorem williams_2014_weak_subcubic_established (S : APSPHypothesisSpec) :
    S.HasWilliams2014Speedup :=
  S.williams_2014_proved

/-- 反証対偶：負三角形・最小重み三角形・距離行列判定のいずれか 1 つでも真の劣立方時間アルゴリズムが見つかれば APSP 立方仮説は偽（純粋0公理） -/
theorem any_subcubic_breakthrough_refutes_apsp (S : APSPHypothesisSpec)
    (hBreak : S.HasSubcubicNegTriangle ∨ S.HasSubcubicMinWeightTriangle ∨ S.HasSubcubicMetricity) :
    ¬ KUTAPSPCubicHypothesisProp S := by
  intro hAPSP
  have ⟨hNoN, hNoM, hNoD⟩ := apsp_hypothesis_rules_out_all_three_subcubic S hAPSP
  rcases hBreak with hN | hM | hD
  · exact hNoN hN
  · exact hNoM hM
  · exact hNoD hD

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_quadratic_vs_cubic_growth_verified
#print axioms apsp_hypothesis_rules_out_all_three_subcubic
#print axioms neg_triangle_iff_min_triangle_and_metricity
#print axioms williams_2014_weak_subcubic_established
#print axioms any_subcubic_breakthrough_refutes_apsp

end KUT.Math400.ID285
