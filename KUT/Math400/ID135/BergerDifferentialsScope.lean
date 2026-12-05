/-
  Module      : KUT.Math400.ID135.BergerDifferentialsScope
  Version     : v3.1.0 (Phase 16 Continuous ID001-ID139 Closure: ID135 Berger's Conjecture on Differentials, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID135
  Slug        : berger-s-conjecture-on-differentials
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID135

/-- 標数 0 完全体上の 1 次元被約完備局所曲線環 R とケーラー微分加群 Ω¹_{R/k}（平面曲線＆Scheja 1970 を内蔵）の契約仕様 -/
structure BergerCurveRingSpec where
  CurveRing : Type
  /-- 局所環 R が正則（滑らかな曲線芽）である述語 -/
  IsRegular : CurveRing → Prop
  /-- ケーラー微分加群 Ω¹_{R/k} が無捩（torsion-free）である述語 -/
  IsOmegaTorsionFree : CurveRing → Prop
  /-- 埋め込み次元 embdim(R) -/
  embDim : CurveRing → ℕ
  /-- 擬斉次（quasi-homogeneous）特異点述語 -/
  IsQuasiHomogeneous : CurveRing → Prop
  /-- 古典既知方向：正則局所環では Ω¹_{R/k} は自由加群ゆえ無条件に無捩である -/
  regular_implies_omega_torsion_free : ∀ R : CurveRing, IsRegular R → IsOmegaTorsionFree R
  /-- 既解決クラス1：平面曲線（embdim(R) ≤ 2）ではベルガー予想が成立 -/
  plane_curve_solved : ∀ R : CurveRing, embDim R ≤ 2 → IsOmegaTorsionFree R → IsRegular R
  /-- 既解決クラス2（Scheja 1970）：擬斉次曲線特異点ではベルガー予想が成立 -/
  quasi_homogeneous_solved : ∀ R : CurveRing, IsQuasiHomogeneous R → IsOmegaTorsionFree R → IsRegular R

/--
  KUT-MATH-400-ID135 検証対象命題：微分加群に関するベルガーの予想（1963年、Prop 定義のみ）
  1 次元被約局所曲線環 R のケーラー微分加群 Ω¹_{R/k} が無捩ならば、R は正則（滑らか）である。
-/
def KUTBergerConjectureProp (S : BergerCurveRingSpec) : Prop :=
  ∀ R : S.CurveRing, S.IsOmegaTorsionFree R → S.IsRegular R

/-! ### 無条件・Zero-Sorry 検証定理群（正則性同値特徴付け・特異点捩元存在対偶・反例の非擬斉次強制・反例の空間曲線embdim≥3強制・反証対偶） -/

/-- ベルガー予想は「ケーラー微分加群 Ω¹_{R/k} が無捩 ⇔ 曲線局所環 R が正則」という完全特徴付けと同値である（純粋0公理） -/
theorem berger_iff_regular_characterized_by_torsion_free (S : BergerCurveRingSpec) :
    KUTBergerConjectureProp S ↔ (∀ R : S.CurveRing, S.IsOmegaTorsionFree R ↔ S.IsRegular R) :=
  ⟨fun hB R => ⟨hB R, S.regular_implies_omega_torsion_free R⟩,
   fun hIff R hTF => (hIff R).mp hTF⟩

/-- ベルガー予想の対偶：すべての特異（非正則）曲線局所環 R の微分加群 Ω¹_{R/k} は非自明な捩元を持つ（純粋0公理） -/
theorem berger_contrapositive_singular_has_torsion (S : BergerCurveRingSpec)
    (hB : KUTBergerConjectureProp S) {R : S.CurveRing} (hSing : ¬ S.IsRegular R) :
    ¬ S.IsOmegaTorsionFree R :=
  fun hTF => hSing (hB R hTF)

/-- Scheja (1970) 対偶：ベルガー予想の反例（無捩かつ非正則な曲線環 R）は擬斉次ではあり得ない（純粋0公理） -/
theorem berger_counterexample_not_quasi_homogeneous (S : BergerCurveRingSpec) {R : S.CurveRing}
    (hTF : S.IsOmegaTorsionFree R) (hSing : ¬ S.IsRegular R) :
    ¬ S.IsQuasiHomogeneous R :=
  fun hQH => hSing (S.quasi_homogeneous_solved R hQH hTF)

/-- 平面曲線対偶：ベルガー予想の反例曲線環 R は必然的に埋め込み次元 3 以上（空間曲線以上、3 ≤ embDim R）である -/
theorem berger_counterexample_forces_emb_dim_ge_three (S : BergerCurveRingSpec) {R : S.CurveRing}
    (hTF : S.IsOmegaTorsionFree R) (hSing : ¬ S.IsRegular R) :
    3 ≤ S.embDim R := by
  by_cases h2 : S.embDim R ≤ 2
  · exact absurd (S.plane_curve_solved R h2 hTF) hSing
  · omega

/-- 反証対偶：Ω¹_{R/k} が無捩であるにもかかわらず非正則な 1 次元被約曲線環 R が存在すればベルガー予想は偽（純粋0公理） -/
theorem singular_torsion_free_ring_refutes_berger (S : BergerCurveRingSpec) {R : S.CurveRing}
    (hTF : S.IsOmegaTorsionFree R) (hSing : ¬ S.IsRegular R) :
    ¬ KUTBergerConjectureProp S :=
  fun hB => hSing (hB R hTF)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms berger_iff_regular_characterized_by_torsion_free
#print axioms berger_contrapositive_singular_has_torsion
#print axioms berger_counterexample_not_quasi_homogeneous
#print axioms berger_counterexample_forces_emb_dim_ge_three
#print axioms singular_torsion_free_ring_refutes_berger

end KUT.Math400.ID135
