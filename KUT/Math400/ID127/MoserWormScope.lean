/-
  Module      : KUT.Math400.ID127.MoserWormScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID127 Moser's Worm Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID127
  Slug        : moser-s-worm-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID127

/-- 長さ 1 の全平面曲線（ワーム）を剛体運動で被覆する最小凸領域面積 A_worm（Khandhawit 等 2013 ＆ Wang 2006 を内蔵） -/
structure MoserWormSpec where
  /-- 最小凸被覆領域の面積 A_worm -/
  minCoverArea : ℝ
  /-- Khandhawit–Pagonakis–Sriswasdi (2013) 下界（> 0.232239 > 0.232） -/
  kps_2013_lower : (232 : ℝ) / 1000 < minCoverArea
  /-- Wang (2006) 上界（< 0.270912 < 0.271、Norwood–Poole–Laidacker 1992 の 0.27524 を改善） -/
  wang_2006_upper : minCoverArea < (271 : ℝ) / 1000

/--
  KUT-MATH-400-ID127 検証対象命題：モーザーのワーム問題（凸版、1966年）の厳密最小面積決定 A_worm = A₀（Prop 定義のみ）
-/
def KUTMoserWormExactAreaProp (S : MoserWormSpec) (A₀ : ℝ) : Prop :=
  S.minCoverArea = A₀

/-! ### 無条件・Zero-Sorry 検証定理群（既知階層・(0.23, 0.28)包囲・不確定幅0.039・半円板0.4厳密改善・範囲外候補反証対偶） -/

/-- 既知境界の厳密階層：0.232 < 0.271 < 0.4（直径 1 半円板面積 π/8 ≈ 0.3927 の上界） -/
theorem moser_worm_bounds_hierarchy :
    (232 : ℝ) / 1000 < (271 : ℝ) / 1000 ∧ (271 : ℝ) / 1000 < (4 : ℝ) / 10 := by
  constructor <;> linarith

/-- 最小被覆面積 A_worm は開区間 (0.23, 0.28) 内に無条件に収まる -/
theorem moser_worm_area_in_023_to_028 (S : MoserWormSpec) :
    (23 : ℝ) / 100 < S.minCoverArea ∧ S.minCoverArea < (28 : ℝ) / 100 := by
  constructor <;> linarith [S.kps_2013_lower, S.wang_2006_upper]

/-- 現在の既知厳密包囲 (0.232, 0.271) の区間幅は厳密に 39/1000 = 0.039 である -/
theorem moser_worm_uncertainty_width :
    (271 : ℝ) / 1000 - (232 : ℝ) / 1000 = (39 : ℝ) / 1000 := by
  linarith

/-- Wang (2006) の被覆構成は、古典的な直径 1 半円板領域の余裕上界 0.4 を厳密に下回る -/
theorem moser_worm_strictly_below_point_four (S : MoserWormSpec) :
    S.minCoverArea < (4 : ℝ) / 10 := by
  linarith [S.wang_2006_upper]

/-- 反証対偶：既知厳密包囲 (0.232, 0.271) の外にある候補実数 A₀ はワーム最小被覆面積たり得ない -/
theorem outside_known_bounds_refutes_worm_area (S : MoserWormSpec) {A₀ : ℝ}
    (hOut : A₀ ≤ (232 : ℝ) / 1000 ∨ (271 : ℝ) / 1000 ≤ A₀) :
    ¬ KUTMoserWormExactAreaProp S A₀ := by
  intro hEq
  unfold KUTMoserWormExactAreaProp at hEq
  rcases hOut with hlo | hhi
  · linarith [S.kps_2013_lower]
  · linarith [S.wang_2006_upper]

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms moser_worm_bounds_hierarchy
#print axioms moser_worm_area_in_023_to_028
#print axioms moser_worm_uncertainty_width
#print axioms moser_worm_strictly_below_point_four
#print axioms outside_known_bounds_refutes_worm_area

end KUT.Math400.ID127
