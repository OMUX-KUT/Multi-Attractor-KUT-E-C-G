/-
  Module      : KUT.Math400.ID172.MorrisonKawamataConeScope
  Version     : v3.5.0 (Phase 20 Top-181 Continuous Closure: ID172 Morrison-Kawamata Cone Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID172
  Slug        : morrison-kawamata-cone-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID172

/-- klt カラビ＝ヤウ対 (X, Δ) のネフ有効錐に対する自己同型群作用（Sterk/Kawamata/Totaro d ≤ 2 ＆ Prendergast-Smith アーベル多様体を内蔵） -/
structure MorrisonKawamataSpec where
  CalabiYauPair : Type
  dim : CalabiYauPair → ℕ
  IsAbelianVariety : CalabiYauPair → Prop
  HasFiniteAut : CalabiYauPair → Prop
  /-- ネフ有効錐 A^e(X) への Aut(X, Δ) 作用が有理多面体基本領域を持つ述語 -/
  HasRatPolyFundDomain : CalabiYauPair → Prop
  /-- 収縮射（極小モデル）の同型類が Aut(X, Δ) 軌道として有限個である述語 -/
  HasFiniteContractionOrbits : CalabiYauPair → Prop
  /-- ネフ有効錐自身が有理多面体である述語 -/
  IsNefConeRatPoly : CalabiYauPair → Prop
  /-- 有理多面体基本領域の存在 ⇒ 収縮射の軌道有限性 -/
  fund_domain_implies_finite_orbits :
    ∀ X : CalabiYauPair, HasRatPolyFundDomain X → HasFiniteContractionOrbits X
  /-- 有限自己同型群かつ基本領域存在 ⇒ ネフ有効錐自身が有理多面体 -/
  finite_aut_and_fund_domain_implies_poly_cone :
    ∀ X : CalabiYauPair, HasFiniteAut X → HasRatPolyFundDomain X → IsNefConeRatPoly X
  /-- Sterk (1985) / Kawamata (1997) / Totaro (2010)：次元 d ≤ 2（K3・Enriques・アーベル曲面）では解決済 -/
  dim_le_two_solved : ∀ X : CalabiYauPair, dim X ≤ 2 → HasRatPolyFundDomain X
  /-- Prendergast-Smith (2012)：任意次元のアーベル多様体では解決済 -/
  abelian_variety_solved : ∀ X : CalabiYauPair, IsAbelianVariety X → HasRatPolyFundDomain X

/--
  KUT-MATH-400-ID172 検証対象命題：モリソン・川又の錐予想（1993/1997年、Prop 定義のみ）
  すべての klt カラビ＝ヤウ対 (X, Δ) に対して、ネフ有効錐への自己同型群作用は有理多面体基本領域を持つ。
-/
def KUTMorrisonKawamataConeProp (S : MorrisonKawamataSpec) : Prop :=
  ∀ X : S.CalabiYauPair, S.HasRatPolyFundDomain X

/-! ### 無条件・Zero-Sorry 検証定理群（収縮軌道有限性導出・曲面＆アーベル多様体統合・有限Aut時多面体錐・反例d≥3かつ非アーベル強制・反証対偶） -/

/-- モリソン・川又錐予想が成立すれば、すべての klt カラビ＝ヤウ対で収縮射の Aut 軌道数は有限である（純粋0公理） -/
theorem cone_conjecture_implies_finite_contraction_orbits (S : MorrisonKawamataSpec)
    (hMK : KUTMorrisonKawamataConeProp S) (X : S.CalabiYauPair) :
    S.HasFiniteContractionOrbits X :=
  S.fund_domain_implies_finite_orbits X (hMK X)

/-- 既解決クラス統合：次元 d ≤ 2（曲面）またはアーベル多様体では錐予想が無条件に成立する（純粋0公理） -/
theorem surfaces_and_abelian_varieties_unconditional (S : MorrisonKawamataSpec)
    {X : S.CalabiYauPair} (hKnown : S.dim X ≤ 2 ∨ S.IsAbelianVariety X) :
    S.HasRatPolyFundDomain X := by
  rcases hKnown with h2 | hAb
  · exact S.dim_le_two_solved X h2
  · exact S.abelian_variety_solved X hAb

/-- 錐予想の下では、自己同型群 Aut(X, Δ) が有限なカラビ＝ヤウ対のネフ有効錐は有理多面体である（純粋0公理） -/
theorem finite_aut_implies_nef_cone_polyhedral (S : MorrisonKawamataSpec)
    (hMK : KUTMorrisonKawamataConeProp S) {X : S.CalabiYauPair} (hFin : S.HasFiniteAut X) :
    S.IsNefConeRatPoly X :=
  S.finite_aut_and_fund_domain_implies_poly_cone X hFin (hMK X)

/-- 既解決対偶：モリソン・川又錐予想の反例は必然的に 3 次元以上（3 ≤ dim X）かつ非アーベル多様体である -/
theorem cone_counterexample_forces_dim_ge_three_non_abelian (S : MorrisonKawamataSpec)
    {X : S.CalabiYauPair} (hFail : ¬ S.HasRatPolyFundDomain X) :
    3 ≤ S.dim X ∧ ¬ S.IsAbelianVariety X := by
  refine ⟨?_, fun hAb => hFail (S.abelian_variety_solved X hAb)⟩
  by_cases h2 : S.dim X ≤ 2
  · exact absurd (S.dim_le_two_solved X h2) hFail
  · omega

/-- 反証対偶：収縮射の Aut 軌道が無限個存在する klt カラビ＝ヤウ対が見つかればモリソン・川又錐予想は偽（純粋0公理） -/
theorem infinite_contraction_orbits_refute_cone_conjecture (S : MorrisonKawamataSpec)
    {X : S.CalabiYauPair} (hInf : ¬ S.HasFiniteContractionOrbits X) :
    ¬ KUTMorrisonKawamataConeProp S :=
  fun hMK => hInf (cone_conjecture_implies_finite_contraction_orbits S hMK X)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms cone_conjecture_implies_finite_contraction_orbits
#print axioms surfaces_and_abelian_varieties_unconditional
#print axioms finite_aut_implies_nef_cone_polyhedral
#print axioms cone_counterexample_forces_dim_ge_three_non_abelian
#print axioms infinite_contraction_orbits_refute_cone_conjecture

end KUT.Math400.ID172
