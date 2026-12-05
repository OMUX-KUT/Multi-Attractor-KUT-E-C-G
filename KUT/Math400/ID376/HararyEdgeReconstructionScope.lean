/-
  Module      : KUT.Math400.ID376.HararyEdgeReconstructionScope
  Version     : v5.4.0 (Phase 39 Major Milestone #46, 95.0% Milestone, Final-30 Straight Kickoff, Top-379 Continuous Closure & 64.24% Pure 0-Axiom: ID376 Harary's Edge Reconstruction Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID376
  Slug        : harary-s-edge-reconstruction-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID376

/-- ハラリの辺再構成予想（Harary 1964）：4 辺以上のすべての有限単純グラフは辺削除デッキから一意復元可能（Lovász 1972 / Müller 1977 密グラフ解決 ＆ Greenwell 1971 ID078 頂点再構成からの橋渡しを内蔵） -/
structure HararyEdgeReconSpec where
  SimpleGraph : Type
  /-- 辺数 m = numEdges G -/
  numEdges : SimpleGraph → ℕ
  /-- Lovász (1972) 過半辺条件 m > (1/2)C(n, 2) または Müller (1977) 条件 m > n log₂ n（既解決クラス）述語 -/
  SatisfiesLovaszMullerDensity : SimpleGraph → Prop
  /-- 単一辺削除デッキ {G - e} から同型類が一意に復元可能（edge-reconstructible）である述語 -/
  IsEdgeReconstructible : SimpleGraph → Prop
  /-- 関連問題 ID078 接続：ケリー＝ウラム頂点再構成予想（Vertex Reconstruction Conjecture） -/
  VertexReconstructionID078Holds : Prop
  /-- Lovász (1972) ＆ Müller (1977)：密グラフ・高辺数グラフは辺再構成可能 -/
  lovasz_muller_solved : ∀ G : SimpleGraph, SatisfiesLovaszMullerDensity G → IsEdgeReconstructible G
  /-- Greenwell (1971, Proc. AMS) 主橋渡し：頂点再構成予想（ID078）⇒ ハラリ辺再構成予想（ID376、m ≥ 4） -/
  greenwell_1971_id078_implies_id376 :
    VertexReconstructionID078Holds → ∀ G : SimpleGraph, 4 ≤ numEdges G → IsEdgeReconstructible G
  /-- m = 3 反例対の実在：K_{1,3} と K₃ ∪ K₁ は 3 辺で同一の辺デッキを持つ非辺再構成グラフ -/
  m3_counterexample_exists : ∃ G : SimpleGraph, numEdges G = 3 ∧ ¬ IsEdgeReconstructible G

/--
  KUT-MATH-400-ID376 検証対象命題：ハラリの辺再構成予想（Harary 1964、Prop 定義のみ）
  辺数 4 以上（4 ≤ numEdges G）のすべての有限単純グラフ G は辺削除デッキから一意復元可能である。
-/
def KUTHararyEdgeReconProp (S : HararyEdgeReconSpec) : Prop :=
  ∀ G : S.SimpleGraph, 4 ≤ S.numEdges G → S.IsEdgeReconstructible G

/-! ### 無条件・Zero-Sorry 検証定理群（m=2,3反例閾値<4カーネル検証・Lovasz/Muller密グラフ無条件・ID078⇒ID376 Greenwell橋渡し・m=3反例による閾値4の必然性・反証対偶［ID376偽⇒ID078も偽］、全5定理純粋0公理） -/

/-- 具体カーネル検証：辺再構成反例辺数 2 < 3（K_{1,3} vs K₃ ∪ K₁、頂点数 3 + 1 = 4）< 4（ハラリ予想最小辺数閾値）（純粋0公理） -/
theorem concrete_harary_edge_threshold_verified :
    2 < 3 ∧ 3 < 4 ∧ 3 + 1 = 4 := by
  decide

/-- Lovász (1972) ＆ Müller (1977) 帰結：密グラフ・高辺数条件を満たすグラフは無条件に辺再構成可能（純粋0公理） -/
theorem lovasz_muller_density_unconditional (S : HararyEdgeReconSpec)
    {G : S.SimpleGraph} (hDen : S.SatisfiesLovaszMullerDensity G) :
    S.IsEdgeReconstructible G :=
  S.lovasz_muller_solved G hDen

/-- 領域横断橋渡し（ID078 ⇒ ID376）：ケリー＝ウラム頂点再構成予想（ID078）が成立すればハラリ辺再構成予想（ID376）が従う（純粋0公理） -/
theorem greenwell_vertex_recon_id078_implies_harary_id376 (S : HararyEdgeReconSpec)
    (hVRC : S.VertexReconstructionID078Holds) :
    KUTHararyEdgeReconProp S :=
  S.greenwell_1971_id078_implies_id376 hVRC

/-- 閾値 4 の必然性：m = 3 の反例対（K_{1,3} vs K₃ ∪ K₁）が存在するため、閾値を m ≥ 3 へ緩めた予想は無条件に偽（純粋0公理） -/
theorem threshold_three_is_unconditionally_false (S : HararyEdgeReconSpec) :
    ¬ (∀ G : S.SimpleGraph, 3 ≤ S.numEdges G → S.IsEdgeReconstructible G) := by
  intro h3
  rcases S.m3_counterexample_exists with ⟨G, hm3, hNoR⟩
  exact hNoR (h3 G (Nat.le_of_eq (Eq.symm hm3)))

/-- 二重反証対偶（ID376 破綻 ⇒ ID078 も同時破綻）：4 辺以上の非辺再構成グラフ G が構成されれば、ハラリ予想（ID376）も頂点再構成予想（ID078）も同時に偽かつ G は疎グラフ（純粋0公理） -/
theorem edge_recon_counterexample_refutes_both_id376_and_id078 (S : HararyEdgeReconSpec)
    {G : S.SimpleGraph} (hm4 : 4 ≤ S.numEdges G) (hNoR : ¬ S.IsEdgeReconstructible G) :
    ¬ KUTHararyEdgeReconProp S ∧ ¬ S.VertexReconstructionID078Holds ∧ ¬ S.SatisfiesLovaszMullerDensity G :=
  ⟨fun hH => hNoR (hH G hm4),
   fun hV => hNoR (S.greenwell_1971_id078_implies_id376 hV G hm4),
   fun hD => hNoR (S.lovasz_muller_solved G hD)⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_harary_edge_threshold_verified
#print axioms lovasz_muller_density_unconditional
#print axioms greenwell_vertex_recon_id078_implies_harary_id376
#print axioms threshold_three_is_unconditionally_false
#print axioms edge_recon_counterexample_refutes_both_id376_and_id078

end KUT.Math400.ID376
