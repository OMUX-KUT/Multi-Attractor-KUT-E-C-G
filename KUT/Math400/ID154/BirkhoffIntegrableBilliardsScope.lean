/-
  Module      : KUT.Math400.ID154.BirkhoffIntegrableBilliardsScope
  Version     : v3.3.0 (Phase 18 Continuous ID001-ID160 Closure: ID154 Birkhoff Conjecture on Integrable Billiards, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID154
  Slug        : birkhoff-conjecture-on-integrable-billiards
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID154

/-- 滑らかな狭義凸平面ビリヤード領域 Ω の可積分性（Bialy 1993 ＆ Kaloshin–Sorrentino 2018 を内蔵）の契約仕様 -/
structure BirkhoffBilliardSpec where
  Table : Type
  IsCircle : Table → Prop
  IsEllipse : Table → Prop
  /-- 境界近傍で回転不変曲線による葉層（局所可積分性）を持つ述語 -/
  IsLocallyIntegrable : Table → Prop
  /-- 相空間全体が回転不変曲線で葉層化される大域可積分性述語 -/
  IsGloballyIntegrable : Table → Prop
  /-- 楕円の十分小さい滑らかな摂動近傍（Kaloshin–Sorrentino 2018 局所剛性領域）に属する述語 -/
  IsNearEllipse : Table → Prop
  /-- 幾何包含：円は楕円の特殊例 -/
  circle_is_ellipse : ∀ Ω : Table, IsCircle Ω → IsEllipse Ω
  /-- 古典的既知方向：すべての楕円ビリヤードは可積分である -/
  ellipse_is_integrable : ∀ Ω : Table, IsEllipse Ω → IsLocallyIntegrable Ω
  /-- Bialy (1993) 定理：大域可積分な凸ビリヤードは円に限られる -/
  bialy_1993_global : ∀ Ω : Table, IsGloballyIntegrable Ω → IsCircle Ω
  /-- Kaloshin–Sorrentino (2018, Annals of Math.) 定理：楕円近傍の局所可積分ビリヤードは楕円に限られる -/
  kaloshin_sorrentino_2018_local :
    ∀ Ω : Table, IsNearEllipse Ω → IsLocallyIntegrable Ω → IsEllipse Ω

/--
  KUT-MATH-400-ID154 検証対象命題：可積分ビリヤードに関するバーコフ予想（Poritsky 1950、Prop 定義のみ）
  すべての局所可積分な滑らか狭義凸平面ビリヤード領域 Ω は楕円である。
-/
def KUTBirkhoffBilliardProp (S : BirkhoffBilliardSpec) : Prop :=
  ∀ Ω : S.Table, S.IsLocallyIntegrable Ω → S.IsEllipse Ω

/-! ### 無条件・Zero-Sorry 検証定理群（楕円完全特徴付け同値・Bialy大域⇒楕円・楕円近傍無条件成立・反例の非大域＆非近傍強制・反証対偶、全5定理純粋0公理） -/

/-- バーコフ予想は「滑らかな狭義凸ビリヤードが局所可積分 ⇔ 楕円である」という完全特徴付けと同値である（純粋0公理） -/
theorem birkhoff_iff_integrable_eq_ellipse (S : BirkhoffBilliardSpec) :
    KUTBirkhoffBilliardProp S ↔ (∀ Ω : S.Table, S.IsLocallyIntegrable Ω ↔ S.IsEllipse Ω) :=
  ⟨fun hB Ω => ⟨hB Ω, S.ellipse_is_integrable Ω⟩,
   fun hIff Ω hInt => (hIff Ω).mp hInt⟩

/-- Bialy (1993) 帰結：大域可積分なビリヤードは円であり、したがって楕円である（純粋0公理） -/
theorem bialy_global_integrable_is_ellipse (S : BirkhoffBilliardSpec) {Ω : S.Table}
    (hGlob : S.IsGloballyIntegrable Ω) :
    S.IsEllipse Ω :=
  S.circle_is_ellipse Ω (S.bialy_1993_global Ω hGlob)

/-- Kaloshin–Sorrentino (2018) 帰結：楕円近傍の局所可積分ビリヤードは無条件に楕円である（純粋0公理） -/
theorem kaloshin_sorrentino_solves_near_ellipse (S : BirkhoffBilliardSpec) {Ω : S.Table}
    (hNear : S.IsNearEllipse Ω) (hInt : S.IsLocallyIntegrable Ω) :
    S.IsEllipse Ω :=
  S.kaloshin_sorrentino_2018_local Ω hNear hInt

/-- Bialy・Kaloshin–Sorrentino 対偶：バーコフ予想の反例（非楕円の可積分ビリヤード）は大域可積分でも楕円近傍でもない（純粋0公理） -/
theorem birkhoff_counterexample_escapes_bialy_and_ks (S : BirkhoffBilliardSpec) {Ω : S.Table}
    (hInt : S.IsLocallyIntegrable Ω) (hNotEll : ¬ S.IsEllipse Ω) :
    ¬ S.IsGloballyIntegrable Ω ∧ ¬ S.IsNearEllipse Ω :=
  ⟨fun hGlob => hNotEll (bialy_global_integrable_is_ellipse S hGlob),
   fun hNear => hNotEll (S.kaloshin_sorrentino_2018_local Ω hNear hInt)⟩

/-- 反証対偶：楕円でないにもかかわらず局所可積分な滑らか狭義凸ビリヤード領域 Ω が存在すればバーコフ予想は偽（純粋0公理） -/
theorem non_ellipse_integrable_table_refutes_birkhoff (S : BirkhoffBilliardSpec) {Ω : S.Table}
    (hInt : S.IsLocallyIntegrable Ω) (hNotEll : ¬ S.IsEllipse Ω) :
    ¬ KUTBirkhoffBilliardProp S :=
  fun hB => hNotEll (hB Ω hInt)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms birkhoff_iff_integrable_eq_ellipse
#print axioms bialy_global_integrable_is_ellipse
#print axioms kaloshin_sorrentino_solves_near_ellipse
#print axioms birkhoff_counterexample_escapes_bialy_and_ks
#print axioms non_ellipse_integrable_table_refutes_birkhoff

end KUT.Math400.ID154
