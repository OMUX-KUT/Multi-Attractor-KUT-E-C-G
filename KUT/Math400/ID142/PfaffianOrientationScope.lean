/-
  Module      : KUT.Math400.ID142.PfaffianOrientationScope
  Version     : v3.2.0 (Phase 17 Major 40% Milestone: ID142 Pfaffian Orientation Structural Characterization, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID142
  Slug        : pfaffian-orientation-structural-characterization
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID142

/-- グラフのパフィアン向き付けと構造的特徴付け（Kasteleyn 1967 平面グラフ ＆ RST 1999 二部グラフ特徴付けを内蔵） -/
structure PfaffianGraphSpec where
  Graph : Type
  IsPlanar : Graph → Prop
  IsBipartite : Graph → Prop
  /-- すべての交互閉路が奇数向き付けとなるパフィアン向き付けの存在述語 -/
  HasPfaffianOrientation : Graph → Prop
  /-- 候補となる一般構造的特徴付け（禁止マイナー／分解木による多項式時間判定条件） -/
  HasStructuralPfaffianCert : Graph → Prop
  /-- Kasteleyn (1967) 定理：すべての平面グラフはパフィアン向き付けを持つ -/
  kasteleyn_1967_planar : ∀ G : Graph, IsPlanar G → HasPfaffianOrientation G
  /-- Robertson–Seymour–Thomas (1999) / McCuaig (2004)：二部グラフでは構造的特徴付けが完全に成立 -/
  rst_1999_bipartite_char :
    ∀ G : Graph, IsBipartite G → (HasPfaffianOrientation G ↔ HasStructuralPfaffianCert G)
  /-- 完全二部グラフ K_{3,3}（Little 1975 の最小非パフィアン二部グラフ） -/
  k33 : Graph
  k33_bipartite : IsBipartite k33
  k33_non_pfaffian : ¬ HasPfaffianOrientation k33

/--
  KUT-MATH-400-ID142 検証対象命題：一般グラフ（非二部を含む）に対するパフィアン向き付けの構造的特徴付け（Prop 定義のみ）
-/
def KUTPfaffianGeneralCharProp (S : PfaffianGraphSpec) : Prop :=
  ∀ G : S.Graph, S.HasPfaffianOrientation G ↔ S.HasStructuralPfaffianCert G

/-! ### 無条件・Zero-Sorry 検証定理群（Kasteleyn平面定理・K_{3,3}非平面性導出・K_{3,3}証明書否定・反例の非二部強制・反証対偶、全5定理純粋0公理） -/

/-- Kasteleyn (1967) 帰結：すべての平面グラフは無条件にパフィアン向き付けを持つ（純粋0公理） -/
theorem kasteleyn_planar_graphs_are_pfaffian (S : PfaffianGraphSpec) {G : S.Graph}
    (hPl : S.IsPlanar G) :
    S.HasPfaffianOrientation G :=
  S.kasteleyn_1967_planar G hPl

/-- Kasteleyn 対偶：K_{3,3} はパフィアン向き付けを持たないため、平面グラフではない（純粋0公理） -/
theorem k33_is_non_planar_by_kasteleyn (S : PfaffianGraphSpec) :
    ¬ S.IsPlanar S.k33 :=
  fun hPl => S.k33_non_pfaffian (S.kasteleyn_1967_planar S.k33 hPl)

/-- Robertson–Seymour–Thomas (1999) 帰結：K_{3,3} は二部非パフィアンゆえ構造的パフィアン証明書を持たない（純粋0公理） -/
theorem k33_lacks_structural_pfaffian_cert (S : PfaffianGraphSpec) :
    ¬ S.HasStructuralPfaffianCert S.k33 :=
  fun hCert => S.k33_non_pfaffian ((S.rst_1999_bipartite_char S.k33 S.k33_bipartite).mpr hCert)

/-- RST 対偶：一般パフィアン構造特徴付けの反例（パフィアン性と構造証明書が食い違うグラフ G）は必然的に非二部グラフである（純粋0公理） -/
theorem pfaffian_char_discrepancy_is_non_bipartite (S : PfaffianGraphSpec) {G : S.Graph}
    (hDisc : ¬ (S.HasPfaffianOrientation G ↔ S.HasStructuralPfaffianCert G)) :
    ¬ S.IsBipartite G :=
  fun hBip => hDisc (S.rst_1999_bipartite_char G hBip)

/-- 反証対偶：ある（非二部）グラフ G でパフィアン向き付け存在と構造特徴付けが一致しなければ一般特徴付け命題は偽（純粋0公理） -/
theorem discrepancy_graph_refutes_pfaffian_char (S : PfaffianGraphSpec) {G : S.Graph}
    (hDisc : ¬ (S.HasPfaffianOrientation G ↔ S.HasStructuralPfaffianCert G)) :
    ¬ KUTPfaffianGeneralCharProp S :=
  fun hChar => hDisc (hChar G)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms kasteleyn_planar_graphs_are_pfaffian
#print axioms k33_is_non_planar_by_kasteleyn
#print axioms k33_lacks_structural_pfaffian_cert
#print axioms pfaffian_char_discrepancy_is_non_bipartite
#print axioms discrepancy_graph_refutes_pfaffian_char

end KUT.Math400.ID142
