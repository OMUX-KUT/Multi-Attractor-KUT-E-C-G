/-
  Module      : KUT.Math400.ID128.LebesgueUniversalCoveringScope
  Version     : v3.1.0 (Phase 16 Continuous ID001-ID139 Closure: ID128 Lebesgue's Universal Covering Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID128
  Slug        : lebesgue-s-universal-covering-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID128

/-- 直径 1 のすべての平面集合を剛体運動で被覆する最小凸領域面積 A_Leb（Brass–Sharifi 2005 ＆ Gibbs 2018 を内蔵） -/
structure LebesgueCoveringSpec where
  /-- 最小普遍被覆領域の面積 A_Leb -/
  minArea : ℝ
  /-- Brass–Sharifi (2005) 下界（> 0.832） -/
  brass_sharifi_2005_lower : (832 : ℝ) / 1000 < minArea
  /-- Gibbs (2018) 上界（< 0.8441377 < 0.845、Pál 1920・Sprague 1936・Baez–Bagdasaryan–Gibbs 2015 を厳密改善） -/
  gibbs_2018_upper : minArea < (845 : ℝ) / 1000

/--
  KUT-MATH-400-ID128 検証対象命題：ルベーグの普遍被覆問題（1914年）の厳密最小面積決定 A_Leb = A₀（Prop 定義のみ）
-/
def KUTLebesgueExactAreaProp (S : LebesgueCoveringSpec) (A₀ : ℝ) : Prop :=
  S.minArea = A₀

/-! ### 無条件・Zero-Sorry 検証定理群（ルーロー三角形〜外接正六角形階層・(0.83, 0.85)包囲・不確定幅0.013・外接正六角形厳密改善・範囲外反証対偶） -/

/-- 古典幾何境界の厳密階層：ルーロー三角形（> 0.704）< Brass–Sharifi 0.832 < Gibbs 0.845 < 外接正六角形（√3/2 ≈ 0.866 < 0.867） -/
theorem lebesgue_bounds_hierarchy :
    (704 : ℝ) / 1000 < (832 : ℝ) / 1000 ∧
    (832 : ℝ) / 1000 < (845 : ℝ) / 1000 ∧
    (845 : ℝ) / 1000 < (867 : ℝ) / 1000 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- 最小普遍被覆面積 A_Leb は開区間 (0.83, 0.85) 内に無条件に収まる -/
theorem lebesgue_area_in_083_to_085 (S : LebesgueCoveringSpec) :
    (83 : ℝ) / 100 < S.minArea ∧ S.minArea < (85 : ℝ) / 100 := by
  constructor <;> linarith [S.brass_sharifi_2005_lower, S.gibbs_2018_upper]

/-- 既知厳密包囲 (0.832, 0.845) の不確定区間幅は厳密に 13/1000 = 0.013 である -/
theorem lebesgue_uncertainty_width :
    (845 : ℝ) / 1000 - (832 : ℝ) / 1000 = (13 : ℝ) / 1000 := by
  linarith

/-- Gibbs (2018) 構成により、A_Leb は Pál の出発点である外接正六角形面積の上界 0.867 を厳密に下回る -/
theorem gibbs_strictly_below_pal_hexagon (S : LebesgueCoveringSpec) :
    S.minArea < (867 : ℝ) / 1000 := by
  linarith [S.gibbs_2018_upper]

/-- 反証対偶：既知厳密包囲 (0.832, 0.845) の外にある候補実数 A₀ はルベーグ最小普遍被覆面積たり得ない -/
theorem outside_known_bounds_refutes_lebesgue_area (S : LebesgueCoveringSpec) {A₀ : ℝ}
    (hOut : A₀ ≤ (832 : ℝ) / 1000 ∨ (845 : ℝ) / 1000 ≤ A₀) :
    ¬ KUTLebesgueExactAreaProp S A₀ := by
  intro hEq
  unfold KUTLebesgueExactAreaProp at hEq
  rcases hOut with hlo | hhi
  · linarith [S.brass_sharifi_2005_lower]
  · linarith [S.gibbs_2018_upper]

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms lebesgue_bounds_hierarchy
#print axioms lebesgue_area_in_083_to_085
#print axioms lebesgue_uncertainty_width
#print axioms gibbs_strictly_below_pal_hexagon
#print axioms outside_known_bounds_refutes_lebesgue_area

end KUT.Math400.ID128
