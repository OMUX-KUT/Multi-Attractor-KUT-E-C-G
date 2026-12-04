/-
  Module      : KUT.Math400.ID078.GraphReconstructionScope
  Version     : v2.7.0 (Phase 12 Continuous Cluster: ID078 Graph Reconstruction Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID078
  Slug        : graph-reconstruction-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID078

/-- 頂点数 n ≥ 3 の有限単純グラフにおける頂点除去デッキ（hypomorphism）と Kelly (1957) 補題・木再構成定理の契約仕様 -/
structure GraphReconstructionSpec where
  Graph : Type
  order : Graph → ℕ
  edgeCount : Graph → ℕ
  GraphIso : Graph → Graph → Prop
  iso_refl : ∀ G : Graph, GraphIso G G
  iso_symm : ∀ {G H : Graph}, GraphIso G H → GraphIso H G
  iso_trans : ∀ {G H K : Graph}, GraphIso G H → GraphIso H K → GraphIso G K
  /-- 同一の頂点除去デッキ（1頂点除去部分グラフ多重集合）を持つ関係（hypomorphic） -/
  SameDeck : Graph → Graph → Prop
  iso_implies_same_deck : ∀ {G H : Graph}, GraphIso G H → SameDeck G H
  same_deck_same_order : ∀ {G H : Graph}, SameDeck G H → order G = order H
  /-- Kelly (1957) 補題：n ≥ 3 のとき辺数は頂点除去デッキから一意に再構成される -/
  kelly_lemma_edges : ∀ {G H : Graph}, 3 ≤ order G → SameDeck G H → edgeCount G = edgeCount H
  /-- 木（Tree）述語と Kelly (1957) 木再構成定理 -/
  IsTree : Graph → Prop
  kelly_1957_trees_reconstructible :
    ∀ {G H : Graph}, 3 ≤ order G → IsTree G → SameDeck G H → GraphIso G H

/--
  KUT-MATH-400-ID078 検証対象命題：グラフ再構成予想（Kelly 1942 / Ulam 1960、Prop 定義のみ）
  頂点数 3 以上の任意の 2 つの有限単純グラフ G, H が同一の頂点除去デッキを持てば G ≅ H である。
-/
def KUTGraphReconstructionProp (S : GraphReconstructionSpec) : Prop :=
  ∀ G H : S.Graph, 3 ≤ S.order G → S.SameDeck G H → S.GraphIso G H

/-! ### 無条件・Zero-Sorry 検証定理群（デッキ同値特徴付け・Kelly辺数＆位数保存・反例非木強制・対称同型・反証対偶、全5定理純粋0公理） -/

/-- グラフ再構成予想は「n ≥ 3 に対して SameDeck G H ⇔ GraphIso G H」と厳密に同値である（純粋0公理） -/
theorem reconstruction_iff_deck_characterizes_iso (S : GraphReconstructionSpec) :
    KUTGraphReconstructionProp S ↔
      (∀ G H : S.Graph, 3 ≤ S.order G → (S.SameDeck G H ↔ S.GraphIso G H)) :=
  ⟨fun hRec G H h3 => ⟨hRec G H h3, S.iso_implies_same_deck⟩,
   fun hIff G H h3 hD => (hIff G H h3).mp hD⟩

/-- Kelly (1957) 補題より、n ≥ 3 で同一デッキを持つ 2 グラフは位数と辺数の双方を無条件に共有する（純粋0公理） -/
theorem kelly_lemma_preserves_order_and_edges (S : GraphReconstructionSpec)
    {G H : S.Graph} (h3 : 3 ≤ S.order G) (hD : S.SameDeck G H) :
    S.order G = S.order H ∧ S.edgeCount G = S.edgeCount H :=
  ⟨S.same_deck_same_order hD, S.kelly_lemma_edges h3 hD⟩

/-- Kelly (1957) 木定理の対偶：n ≥ 3 で同一デッキかつ非同型な反例対 (G, H) において、G は木ではあり得ない（純粋0公理） -/
theorem reconstruction_counterexample_cannot_be_tree (S : GraphReconstructionSpec)
    {G H : S.Graph} (h3 : 3 ≤ S.order G) (hD : S.SameDeck G H) (hNotIso : ¬ S.GraphIso G H) :
    ¬ S.IsTree G :=
  fun hT => hNotIso (S.kelly_1957_trees_reconstructible h3 hT hD)

/-- 再構成予想とグラフ同型の対称性より、SameDeck G H から逆向きの同型 GraphIso H G も従う（純粋0公理） -/
theorem reconstruction_yields_symmetric_iso (S : GraphReconstructionSpec)
    (hRec : KUTGraphReconstructionProp S) {G H : S.Graph}
    (h3 : 3 ≤ S.order G) (hD : S.SameDeck G H) :
    S.GraphIso H G :=
  S.iso_symm (hRec G H h3 hD)

/-- 反証対偶：頂点数 3 以上で同一の頂点除去デッキを持ちながら非同型なグラフ対が存在すれば再構成予想は偽（純粋0公理） -/
theorem hypomorphic_noniso_pair_refutes_reconstruction (S : GraphReconstructionSpec)
    {G H : S.Graph} (h3 : 3 ≤ S.order G) (hD : S.SameDeck G H) (hNotIso : ¬ S.GraphIso G H) :
    ¬ KUTGraphReconstructionProp S :=
  fun hRec => hNotIso (hRec G H h3 hD)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms reconstruction_iff_deck_characterizes_iso
#print axioms kelly_lemma_preserves_order_and_edges
#print axioms reconstruction_counterexample_cannot_be_tree
#print axioms reconstruction_yields_symmetric_iso
#print axioms hypomorphic_noniso_pair_refutes_reconstruction

end KUT.Math400.ID078
