/-
  Module      : KUT.Math400.ID136.WanderingDomainsScope
  Version     : v3.1.0 (Phase 16 Continuous ID001-ID139 Closure: ID136 Wandering Domains in Transcendental Dynamics, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID136
  Slug        : wandering-domains-in-transcendental-dynamics
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID136

/-- 複素力学系の遊走領域（Sullivan 1985・Eremenko–Lyubich 1992・Bishop 2015 を内蔵）の契約仕様 -/
structure TranscendentalDynamicsSpec where
  MeromorphicMap : Type
  IsRational : MeromorphicMap → Prop
  /-- Speiser クラス S（特異値集合が有限） -/
  IsInSpeiserClass : MeromorphicMap → Prop
  /-- Eremenko–Lyubich クラス B（特異値集合が有界） -/
  IsInEremenkoLyubichClass : MeromorphicMap → Prop
  HasWanderingDomain : MeromorphicMap → Prop
  /-- 単連結かつ振動型（oscillating）の遊走領域を持つ述語 -/
  HasSimplyConnectedOscillatingWD : MeromorphicMap → Prop
  /-- Sullivan (1985) 非遊走領域定理：すべての有理写像は遊走領域を持たない -/
  sullivan_1985_no_wandering : ∀ f : MeromorphicMap, IsRational f → ¬ HasWanderingDomain f
  /-- Eremenko–Lyubich (1992) / Goldberg–Keen (1986)：Speiser クラス S の整関数は遊走領域を持たない -/
  eremenko_lyubich_1992_speiser : ∀ f : MeromorphicMap, IsInSpeiserClass f → ¬ HasWanderingDomain f
  /-- クラス包含：S ⊆ B（有限特異値集合は有界） -/
  speiser_subset_class_B : ∀ f : MeromorphicMap, IsInSpeiserClass f → IsInEremenkoLyubichClass f
  /-- Bishop (2015) 定理：クラス B には遊走領域を持つ超越整関数が実在する -/
  bishop_2015_class_B_wandering : ∃ f : MeromorphicMap, IsInEremenkoLyubichClass f ∧ HasWanderingDomain f

/--
  KUT-MATH-400-ID136 検証対象命題（代表分岐）：クラス B における単連結振動型遊走領域の非存在予想（Prop 定義のみ）
-/
def KUTClassBNoOscillatingSimplyConnWDProp (S : TranscendentalDynamicsSpec) : Prop :=
  ∀ f : S.MeromorphicMap, S.IsInEremenkoLyubichClass f → ¬ S.HasSimplyConnectedOscillatingWD f

/-! ### 無条件・Zero-Sorry 検証定理群（遊走領域の有理＆Speiser排除・BishopのB\S厳密分離・超越性強制・Speiser適用・反証対偶、全5定理純粋0公理） -/

/-- Sullivan・Eremenko–Lyubich 対偶：遊走領域を持つ任意の写像 f は有理写像でも Speiser クラス S でもない（純粋0公理） -/
theorem wandering_domain_excludes_rational_and_speiser (S : TranscendentalDynamicsSpec)
    {f : S.MeromorphicMap} (hW : S.HasWanderingDomain f) :
    ¬ S.IsRational f ∧ ¬ S.IsInSpeiserClass f :=
  ⟨fun hR => S.sullivan_1985_no_wandering f hR hW,
   fun hSp => S.eremenko_lyubich_1992_speiser f hSp hW⟩

/-- Bishop (2015) と Eremenko–Lyubich (1992) の結合により、クラス B は Speiser クラス S を真に含む（B \ S ≠ ∅、純粋0公理） -/
theorem bishop_witness_separates_class_B_from_speiser (S : TranscendentalDynamicsSpec) :
    ∃ f : S.MeromorphicMap, S.IsInEremenkoLyubichClass f ∧ ¬ S.IsInSpeiserClass f := by
  obtain ⟨f, hB, hW⟩ := S.bishop_2015_class_B_wandering
  exact ⟨f, hB, fun hSp => S.eremenko_lyubich_1992_speiser f hSp hW⟩

/-- Bishop (2015) の証人写像は Sullivan 定理により必然的に非有理（超越）写像である（純粋0公理） -/
theorem bishop_witness_is_transcendental (S : TranscendentalDynamicsSpec) :
    ∃ f : S.MeromorphicMap, ¬ S.IsRational f ∧ S.HasWanderingDomain f := by
  obtain ⟨f, _, hW⟩ := S.bishop_2015_class_B_wandering
  exact ⟨f, fun hR => S.sullivan_1985_no_wandering f hR hW, hW⟩

/-- クラス B 分類予想の下では、包含 S ⊆ B より Speiser クラス S でも単連結振動型遊走領域は非存在（純粋0公理） -/
theorem class_B_classification_applies_to_speiser (S : TranscendentalDynamicsSpec)
    (hC : KUTClassBNoOscillatingSimplyConnWDProp S) {f : S.MeromorphicMap}
    (hSp : S.IsInSpeiserClass f) :
    ¬ S.HasSimplyConnectedOscillatingWD f :=
  hC f (S.speiser_subset_class_B f hSp)

/-- 反証対偶：クラス B 内に単連結振動型遊走領域を持つ超越整関数が構成されれば予想は偽である（純粋0公理） -/
theorem class_B_oscillating_wd_refutes_conjecture (S : TranscendentalDynamicsSpec)
    {f : S.MeromorphicMap} (hB : S.IsInEremenkoLyubichClass f)
    (hOsc : S.HasSimplyConnectedOscillatingWD f) :
    ¬ KUTClassBNoOscillatingSimplyConnWDProp S :=
  fun hC => hC f hB hOsc

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms wandering_domain_excludes_rational_and_speiser
#print axioms bishop_witness_separates_class_B_from_speiser
#print axioms bishop_witness_is_transcendental
#print axioms class_B_classification_applies_to_speiser
#print axioms class_B_oscillating_wd_refutes_conjecture

end KUT.Math400.ID136
