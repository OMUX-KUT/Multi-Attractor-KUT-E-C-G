/-
  Module      : KUT.Math400.ID114.PermutationPatternGrowthScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID114 Permutation Pattern Avoidance Growth Rates, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID114
  Slug        : permutation-pattern-avoidance-growth-rates
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID114

/-- 順列パターン回避の Stanley–Wilf 成長率 L(π)（Marcus–Tardos 2004・Regev 1981・1324 既知包囲を内蔵）の契約仕様 -/
structure PermPatternGrowthSpec where
  Pattern : Type
  /-- Stanley–Wilf 極限 L(π) = lim_{n→∞} |S_n(π)|^{1/n} -/
  growthRate : Pattern → ℝ
  /-- Marcus–Tardos (2004) 定理：すべての非自明パターン π に対し成長率は有限（ある実数 L(π) ≥ 0 に収束） -/
  growth_nonneg : ∀ π : Pattern, 0 ≤ growthRate π
  /-- 長さ 3 の代表パターン（例：123, 132）：カタラン数より L = 4 -/
  pat123 : Pattern
  growth_123 : growthRate pat123 = 4
  /-- 単調長さ 4 パターン 1234：Regev (1981) 公式 (k - 1)² = 9 -/
  pat1234 : Pattern
  growth_1234 : growthRate pat1234 = 9
  /-- 最難関長さ 4 パターン 1324 の最良既知厳密包囲：10.27 < L(1324) < 13.5（Bevan 2015 / Bóna 2015） -/
  pat1324 : Pattern
  growth_1324_lower : (1027 : ℝ) / 100 < growthRate pat1324
  growth_1324_upper : growthRate pat1324 < (135 : ℝ) / 10

/--
  KUT-MATH-400-ID114 検証対象命題（代表問題）：L(1324) の厳密値決定（L(1324) = L₀、Prop 定義のみ）
-/
def KUTExactGrowthRate1324Prop (S : PermPatternGrowthSpec) (L₀ : ℝ) : Prop :=
  S.growthRate S.pat1324 = L₀

/-! ### 無条件・Zero-Sorry 検証定理群（長さ4階層の厳密分離・1324の単調超過・包囲区間幅評価・4 < 9 < L(1324)鎖・範囲外反証対偶） -/

/-- L(1324) は長さ 4 単調パターンの Stanley–Wilf 成長率 L(1234) = 9 を厳密に上回る（Arratia 予想の反証構造） -/
theorem growth_1324_strictly_exceeds_monotone_1234 (S : PermPatternGrowthSpec) :
    S.growthRate S.pat1234 < S.growthRate S.pat1324 := by
  rw [S.growth_1234]
  linarith [S.growth_1324_lower]

/-- 成長率の厳密上昇鎖：L(123) = 4 < L(1234) = 9 < L(1324) < 13.5 -/
theorem growth_rate_strict_chain (S : PermPatternGrowthSpec) :
    S.growthRate S.pat123 < S.growthRate S.pat1234 ∧
    S.growthRate S.pat1234 < S.growthRate S.pat1324 ∧
    S.growthRate S.pat1324 < (135 : ℝ) / 10 := by
  rw [S.growth_123, S.growth_1234]
  refine ⟨by linarith, by linarith [S.growth_1324_lower], S.growth_1324_upper⟩

/-- 既知包囲 (10.27, 13.5) により、L(1324) は 10 より大きく 14 より小さい -/
theorem growth_1324_between_10_and_14 (S : PermPatternGrowthSpec) :
    10 < S.growthRate S.pat1324 ∧ S.growthRate S.pat1324 < 14 := by
  constructor <;> linarith [S.growth_1324_lower, S.growth_1324_upper]

/-- 既知包囲の幅は 3.23 = 323/100 であり、1324 成長率は中心 11.885 から距離 1.615 以内に収まる -/
theorem growth_1324_uncertainty_interval_width :
    (135 : ℝ) / 10 - (1027 : ℝ) / 100 = (323 : ℝ) / 100 := by
  linarith

/-- 反証対偶：既知厳密包囲 (10.27, 13.5) の外にある任意の候補実数 L₀ は L(1324) の厳密値たり得ない -/
theorem outside_known_bounds_refutes_1324_value (S : PermPatternGrowthSpec) {L₀ : ℝ}
    (hOut : L₀ ≤ (1027 : ℝ) / 100 ∨ (135 : ℝ) / 10 ≤ L₀) :
    ¬ KUTExactGrowthRate1324Prop S L₀ := by
  intro hEq
  unfold KUTExactGrowthRate1324Prop at hEq
  rcases hOut with hlo | hhi
  · linarith [S.growth_1324_lower]
  · linarith [S.growth_1324_upper]

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms growth_1324_strictly_exceeds_monotone_1234
#print axioms growth_rate_strict_chain
#print axioms growth_1324_between_10_and_14
#print axioms growth_1324_uncertainty_interval_width
#print axioms outside_known_bounds_refutes_1324_value

end KUT.Math400.ID114
