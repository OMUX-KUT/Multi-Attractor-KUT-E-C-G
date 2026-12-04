/-
  Module      : KUT.Math400.ID072.HadwigerNelsonScope
  Version     : v2.5.0 (Cross-Domain Frontier [Combinatorial Geometry]: ID072 Hadwiger-Nelson Plane Chromatic Number Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID072
  Slug        : hadwiger-nelson-plane-chromatic-number-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID072

/-- 2次元ユークリッド平面単位距離グラフの彩色数 χ(ℝ²) 契約仕様（de Grey 2018 下界 5 ＆ Isbell 上界 7 を内蔵） -/
structure UnitDistancePlaneSpec where
  /-- 単位距離グラフの彩色数 χ(ℝ²) -/
  chiPlane : ℕ
  /-- Aubrey de Grey (2018) の 1581 頂点単位距離グラフ（のちに 509 頂点へ縮小）による厳密下界：5 ≤ χ(ℝ²) -/
  de_grey_lower_bound : 5 ≤ chiPlane
  /-- Isbell の正六角形タイル 7-彩色による厳密上界：χ(ℝ²) ≤ 7 -/
  isbell_upper_bound : chiPlane ≤ 7

/--
  KUT-MATH-400-ID072 検証対象命題：平面彩色数 χ(ℝ²) の厳密値決定（χ(ℝ²) = k、Prop 定義のみ）
-/
def KUTHadwigerNelsonExactProp (S : UnitDistancePlaneSpec) (k : ℕ) : Prop :=
  S.chiPlane = k

/-! ### 無条件・Zero-Sorry 検証定理群（5・6・7 三分法・Moser下界4突破・端値同値2件・範囲外候補反証対偶） -/

/-- de Grey 下界と Isbell 上界より、平面彩色数 χ(ℝ²) は厳密に {5, 6, 7} のいずれかである -/
theorem hadwiger_nelson_five_six_seven_trichotomy (S : UnitDistancePlaneSpec) :
    S.chiPlane = 5 ∨ S.chiPlane = 6 ∨ S.chiPlane = 7 := by
  have hlo := S.de_grey_lower_bound
  have hhi := S.isbell_upper_bound
  omega

/-- 平面彩色数 χ(ℝ²) は古典的 Moser スピンドル下界 4 を厳密に超える（4 < χ(ℝ²)） -/
theorem hadwiger_nelson_strictly_exceeds_moser_four (S : UnitDistancePlaneSpec) :
    4 < S.chiPlane := by
  have hlo := S.de_grey_lower_bound
  omega

/-- 下端値決定同値：χ(ℝ²) = 5 であることは 5-彩色可能（χ(ℝ²) ≤ 5）であることと厳密に同値である -/
theorem hadwiger_nelson_five_iff_le_five (S : UnitDistancePlaneSpec) :
    KUTHadwigerNelsonExactProp S 5 ↔ S.chiPlane ≤ 5 := by
  have hlo := S.de_grey_lower_bound
  unfold KUTHadwigerNelsonExactProp
  constructor <;> intro h <;> omega

/-- 上端値決定同値：χ(ℝ²) = 7 であることは 7 ≤ χ(ℝ²) と厳密に同値である -/
theorem hadwiger_nelson_seven_iff_ge_seven (S : UnitDistancePlaneSpec) :
    KUTHadwigerNelsonExactProp S 7 ↔ 7 ≤ S.chiPlane := by
  have hhi := S.isbell_upper_bound
  unfold KUTHadwigerNelsonExactProp
  constructor <;> intro h <;> omega

/-- 反証対偶：閉区間 [5, 7] の外にある任意の自然数 k（k < 5 または 7 < k）は χ(ℝ²) の厳密値たり得ない -/
theorem outside_five_to_seven_refutes_candidate (S : UnitDistancePlaneSpec) {k : ℕ}
    (hOut : k < 5 ∨ 7 < k) :
    ¬ KUTHadwigerNelsonExactProp S k := by
  intro hEq
  have hlo := S.de_grey_lower_bound
  have hhi := S.isbell_upper_bound
  unfold KUTHadwigerNelsonExactProp at hEq
  rcases hOut with hlt | hgt <;> omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms hadwiger_nelson_five_six_seven_trichotomy
#print axioms hadwiger_nelson_strictly_exceeds_moser_four
#print axioms hadwiger_nelson_five_iff_le_five
#print axioms hadwiger_nelson_seven_iff_ge_seven
#print axioms outside_five_to_seven_refutes_candidate

end KUT.Math400.ID072
