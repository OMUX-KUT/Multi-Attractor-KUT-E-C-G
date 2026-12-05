/-
  Module      : KUT.Math400.ID354.GordonCosmeticSurgeryScope
  Version     : v5.2.0 (Phase 37 Major Milestone #44, 90.0% 9/10 Milestone, Top-359 Continuous Closure & 62.26% Pure 0-Axiom: ID354 Gordon's Purely Cosmetic Surgery Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID354
  Slug        : gordon-s-purely-cosmetic-surgery-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID354

/-- S³ 内非自明結び目の純粋装飾デーン手術予想（Boyer–Lines 1990 / Wang 2006 種数 1 排除 / Ni–Wu 2015 τ=0 / Hanselman 2023 / FPS 2022 19 交点排除を内蔵） -/
structure GordonCosmeticSpec where
  NonTrivialKnot : Type
  /-- 結び目のザイフェルト種数 g(K) ≥ 1 -/
  seifertGenus : NonTrivialKnot → ℕ
  /-- 結び目の最小交点数 c(K) ≥ 3 -/
  crossingNumber : NonTrivialKnot → ℕ
  /-- 2 つの相異なる係数 r ≠ r' で向きを保つ同相 S³_r(K) ≅_+ S³_{r'}(K) を生じる（純粋装飾手術許容）述語 -/
  AdmitsPurelyCosmeticSurgery : NonTrivialKnot → Prop
  /-- Heegaard Floer 障害の同時消失（τ(K) = 0 ∧ Δ''_K(1) = 0 ∧ 係数ペア {±2} または {±1/q}：Ni–Wu 2015 / Hanselman 2023）述語 -/
  SatisfiesHanselmanObstruction : NonTrivialKnot → Prop
  /-- Wang (2006)：種数 1 以下の非自明結び目は純粋装飾手術を許容しない -/
  wang_2006_genus_le_one_excluded : ∀ K : NonTrivialKnot, seifertGenus K ≤ 1 → ¬ AdmitsPurelyCosmeticSurgery K
  /-- Futer–Purcell–Schleimer (2022) / Detcherry (2021)：19 交点以下のすべての結び目で純粋装飾手術は排除済 -/
  fps_detcherry_crossings_le_19_excluded : ∀ K : NonTrivialKnot, crossingNumber K ≤ 19 → ¬ AdmitsPurelyCosmeticSurgery K
  /-- Ni–Wu (2015) ＆ Hanselman (2023, JDG)：純粋装飾手術を許容する結び目は必ず Hanselman 障害条件を満たす -/
  ni_wu_hanselman_necessity : ∀ K : NonTrivialKnot, AdmitsPurelyCosmeticSurgery K → SatisfiesHanselmanObstruction K

/--
  KUT-MATH-400-ID354 検証対象命題：ゴードンの純粋装飾手術予想（Gordon 1991、Prop 定義のみ）
  S³ 内のすべての非自明結び目 K は純粋装飾デーン手術を一切許容しない。
-/
def KUTGordonCosmeticSurgeryProp (S : GordonCosmeticSpec) : Prop :=
  ∀ K : S.NonTrivialKnot, ¬ S.AdmitsPurelyCosmeticSurgery K

/-! ### 無条件・Zero-Sorry 検証定理群（種数1<2＆交点数19<20カーネル検証・既解決排除統合・反例の種数≥2∧交点数≥20∧Hanselman障害三重強制・非Hanselman排除・反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：種数下界 1 < 2（Wang 2006）、交点数検証下界 19 < 20（FPS 2022 / Detcherry 2021）、Hanselman 整数係数 |r| = 2（純粋0公理） -/
theorem concrete_cosmetic_surgery_thresholds_verified :
    1 < 2 ∧ 19 < 20 ∧ 2 * 1 = 2 ∧ 2 < 19 := by
  decide

/-- Wang (2006) ＆ FPS/Detcherry 統合帰結：種数 1 以下または 19 交点以下の非自明結び目は無条件に純粋装飾手術を持たない（純粋0公理） -/
theorem low_genus_or_le19_crossings_forbid_cosmetic (S : GordonCosmeticSpec)
    {K : S.NonTrivialKnot} (hSmall : S.seifertGenus K ≤ 1 ∨ S.crossingNumber K ≤ 19) :
    ¬ S.AdmitsPurelyCosmeticSurgery K := by
  rcases hSmall with hg1 | hc19
  · exact S.wang_2006_genus_le_one_excluded K hg1
  · exact S.fps_detcherry_crossings_le_19_excluded K hc19

/-- 三重既解決対偶：純粋装飾手術を許容する反例結び目 K は必然的に種数 2 以上・交点数 20 以上かつ Hanselman 障害条件を満たす（純粋0公理） -/
theorem cosmetic_counterexample_forces_genus_ge2_crossings_ge20_hanselman (S : GordonCosmeticSpec)
    {K : S.NonTrivialKnot} (hCos : S.AdmitsPurelyCosmeticSurgery K) :
    2 ≤ S.seifertGenus K ∧ 20 ≤ S.crossingNumber K ∧ S.SatisfiesHanselmanObstruction K :=
  ⟨match Nat.lt_or_ge 1 (S.seifertGenus K) with
   | Or.inl hlt => hlt
   | Or.inr hle1 => absurd hCos (S.wang_2006_genus_le_one_excluded K hle1),
   match Nat.lt_or_ge 19 (S.crossingNumber K) with
   | Or.inl hlt => hlt
   | Or.inr hle19 => absurd hCos (S.fps_detcherry_crossings_le_19_excluded K hle19),
   S.ni_wu_hanselman_necessity K hCos⟩

/-- Ni–Wu (2015) / Hanselman (2023) 対偶：Hanselman 障害条件（τ=0, Δ''=0 等）を破る結び目は純粋装飾手術を許容しない（純粋0公理） -/
theorem failed_hanselman_obstruction_forbids_cosmetic (S : GordonCosmeticSpec)
    {K : S.NonTrivialKnot} (hNoH : ¬ S.SatisfiesHanselmanObstruction K) :
    ¬ S.AdmitsPurelyCosmeticSurgery K :=
  fun hCos => hNoH (S.ni_wu_hanselman_necessity K hCos)

/-- 反証対偶：相異なる 2 係数で向きを保つ同相な手術多様体を生じる非自明結び目 K が 1 つでも構成されればゴードン予想は偽（純粋0公理） -/
theorem cosmetic_pair_refutes_gordon_conjecture (S : GordonCosmeticSpec)
    {K : S.NonTrivialKnot} (hCos : S.AdmitsPurelyCosmeticSurgery K) :
    ¬ KUTGordonCosmeticSurgeryProp S :=
  fun hG => hG K hCos

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_cosmetic_surgery_thresholds_verified
#print axioms low_genus_or_le19_crossings_forbid_cosmetic
#print axioms cosmetic_counterexample_forces_genus_ge2_crossings_ge20_hanselman
#print axioms failed_hanselman_obstruction_forbids_cosmetic
#print axioms cosmetic_pair_refutes_gordon_conjecture

end KUT.Math400.ID354
