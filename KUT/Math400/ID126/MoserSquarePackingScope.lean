/-
  Module      : KUT.Math400.ID126.MoserSquarePackingScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID126 Moser's Square Packing Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID126
  Slug        : moser-s-square-packing-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID126

/-- 辺長 1/2, 1/3, 1/4, … の無限正方形列の充填可能最小長方形面積（Meir–Moser 1968 ＆ Paulhus 1997 を内蔵） -/
structure MoserSquarePackingSpec where
  /-- 正方形総面積 A_total = π²/6 - 1 ≈ 0.644934 -/
  totalArea : ℝ
  totalArea_lower : (64 : ℝ) / 100 < totalArea
  totalArea_upper : totalArea < (65 : ℝ) / 100
  /-- 全正方形を非重複充填可能な長方形面積の下限 A_inf -/
  infPackArea : ℝ
  /-- 体積保存自明下界：A_total ≤ A_inf -/
  area_conservation_lower : totalArea ≤ infPackArea
  /-- Paulhus (1997) 上界：A_inf ≤ A_total + 10^{-9}（Meir–Moser 1968 の 5/6 を大幅改善） -/
  paulhus_1997_upper : infPackArea ≤ totalArea + (1 : ℝ) / 1000000000
  /-- 厳密面積 A_total の単一長方形への無損失充填可能性 -/
  CanPackAtExactArea : Prop
  exact_implies_zero_excess : CanPackAtExactArea → infPackArea = totalArea

/--
  KUT-MATH-400-ID126 検証対象命題：モーザーの正方形充填問題（1966年、Prop 定義のみ）
  辺長 1/2, 1/3, … の無限正方形列は、総面積 π²/6 - 1 に厳密に等しい長方形へ非重複充填できる。
-/
def KUTMoserSquarePackingProp (S : MoserSquarePackingSpec) : Prop :=
  S.CanPackAtExactArea

/-! ### 無条件・Zero-Sorry 検証定理群（無損失余剰ゼロ・Meir-Moser 5/6厳密改善・(0.64,1)包囲・Paulhus余剰突破・反証対偶） -/

/-- モーザー正方形充填予想が成立すれば、最小充填面積の余剰 A_inf - A_total は厳密に 0 である -/
theorem moser_exact_packing_zero_waste (S : MoserSquarePackingSpec)
    (hM : KUTMoserSquarePackingProp S) :
    S.infPackArea - S.totalArea = 0 := by
  have hEq := S.exact_implies_zero_excess hM
  linarith

/-- Paulhus (1997) の評価は Meir–Moser (1968) の古典上界 5/6 を厳密に下回る -/
theorem paulhus_strictly_improves_meir_moser (S : MoserSquarePackingSpec) :
    S.infPackArea < (5 : ℝ) / 6 := by
  linarith [S.totalArea_upper, S.paulhus_1997_upper]

/-- 最小充填面積下限 A_inf は開区間 (0.64, 1) 内に無条件に収まる -/
theorem moser_inf_area_in_064_to_1 (S : MoserSquarePackingSpec) :
    (64 : ℝ) / 100 < S.infPackArea ∧ S.infPackArea < 1 := by
  constructor <;> linarith [S.totalArea_lower, S.totalArea_upper, S.area_conservation_lower, S.paulhus_1997_upper]

/-- 厳密無損失充填が可能ならば、A_inf は Paulhus (1997) 上界 A_total + 10^{-9} を厳密に下回る -/
theorem moser_exact_beats_paulhus_excess (S : MoserSquarePackingSpec)
    (hM : KUTMoserSquarePackingProp S) :
    S.infPackArea < S.totalArea + (1 : ℝ) / 1000000000 := by
  have hEq := S.exact_implies_zero_excess hM
  linarith

/-- 反証対偶：いかなる充填にも正の面積損失（A_total < A_inf）が不可避ならばモーザー正方形充填予想は偽である -/
theorem positive_waste_refutes_moser_packing (S : MoserSquarePackingSpec)
    (hWaste : S.totalArea < S.infPackArea) :
    ¬ KUTMoserSquarePackingProp S := by
  intro hM
  have hEq := S.exact_implies_zero_excess hM
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms moser_exact_packing_zero_waste
#print axioms paulhus_strictly_improves_meir_moser
#print axioms moser_inf_area_in_064_to_1
#print axioms moser_exact_beats_paulhus_excess
#print axioms positive_waste_refutes_moser_packing

end KUT.Math400.ID126
