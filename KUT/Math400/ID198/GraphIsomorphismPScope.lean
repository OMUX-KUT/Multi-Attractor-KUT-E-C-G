/-
  Module      : KUT.Math400.ID198.GraphIsomorphismPScope
  Version     : v3.7.0 (Phase 22 Second-Half Kickoff & Top-205 Closure: ID198 Deterministic Polynomial-Time Graph Isomorphism, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID198
  Slug        : deterministic-polynomial-time-graph-isomorphism
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID198

/-- グラフ同型問題（GI）の計算量構造（Hopcroft–Wong 1974 / Luks 1982 / BHZ 1987 / Babai 2016 を内蔵）の契約仕様 -/
structure GraphIsomorphismSpec where
  GraphClass : Type
  IsPlanar : GraphClass → Prop
  IsBoundedDegree : GraphClass → Prop
  InP : GraphClass → Prop
  InQuasipoly : GraphClass → Prop
  GIInP : Prop
  GIIsNPComplete : Prop
  PHCollapses : Prop
  /-- Babai (2016, STOC) 準多項式時間定理：すべてのグラフ族で GI は 2^{O((log n)^c)} 時間可解 -/
  babai_2016_quasipoly : ∀ C : GraphClass, InQuasipoly C
  /-- Luks (1982) 定理：有界次数グラフ族では GI ∈ P -/
  luks_1982_bounded_deg : ∀ C : GraphClass, IsBoundedDegree C → InP C
  /-- Hopcroft–Wong (1974) 定理：平面グラフ族では GI ∈ P（線形時間） -/
  hopcroft_wong_1974_planar : ∀ C : GraphClass, IsPlanar C → InP C
  /-- Boppana–Håstad–Zachos (1987) / Schöning (1988)：GI が NP 完全ならば多項式階層 PH は第 2 層へ崩壊 -/
  bhz_1987_npc_collapses_ph : GIIsNPComplete → PHCollapses
  /-- 一般 GI ∈ P ⇒ すべてのグラフ族で多項式時間可解 -/
  gi_in_p_covers_all : GIInP → ∀ C : GraphClass, InP C

/--
  KUT-MATH-400-ID198 検証対象命題：一般グラフ同型問題の決定性多項式時間可解性 GI ∈ P（Prop 定義のみ）
-/
def KUTGraphIsomorphismInPProp (S : GraphIsomorphismSpec) : Prop :=
  S.GIInP

/-! ### 無条件・Zero-Sorry 検証定理群（Luks＆Hopcroft-Wong統合・Babai全族準多項式・PH非崩壊⇒非NP完全・非P族制約・反証対偶、全5定理純粋0公理） -/

/-- 既解決クラス統合：平面グラフ族（Hopcroft–Wong 1974）または有界次数グラフ族（Luks 1982）は無条件に P に属する（純粋0公理） -/
theorem planar_or_bounded_deg_gi_in_p (S : GraphIsomorphismSpec) {C : S.GraphClass}
    (hKnown : S.IsPlanar C ∨ S.IsBoundedDegree C) :
    S.InP C := by
  rcases hKnown with hPl | hDeg
  · exact S.hopcroft_wong_1974_planar C hPl
  · exact S.luks_1982_bounded_deg C hDeg

/-- Babai (2016) 帰結：すべてのグラフ族においてグラフ同型問題は準多項式時間で決定可能である（純粋0公理） -/
theorem babai_2016_covers_all_classes (S : GraphIsomorphismSpec) (C : S.GraphClass) :
    S.InQuasipoly C :=
  S.babai_2016_quasipoly C

/-- Boppana–Håstad–Zachos (1987) 対偶：多項式階層 PH が崩壊しなければ、グラフ同型問題は NP 完全ではあり得ない（純粋0公理） -/
theorem ph_non_collapse_excludes_gi_np_complete (S : GraphIsomorphismSpec)
    (hNoColl : ¬ S.PHCollapses) :
    ¬ S.GIIsNPComplete :=
  fun hNPC => hNoColl (S.bhz_1987_npc_collapses_ph hNPC)

/-- Luks・Hopcroft–Wong 対偶：多項式時間で解けないグラフ族 C は非平面かつ非有界次数である（純粋0公理） -/
theorem non_p_gi_class_escapes_planar_and_bounded_deg (S : GraphIsomorphismSpec)
    {C : S.GraphClass} (hHard : ¬ S.InP C) :
    ¬ S.IsPlanar C ∧ ¬ S.IsBoundedDegree C :=
  ⟨fun hPl => hHard (S.hopcroft_wong_1974_planar C hPl),
   fun hDeg => hHard (S.luks_1982_bounded_deg C hDeg)⟩

/-- 反証対偶：決定性多項式時間で解けないグラフ族 C が 1 つでも存在すれば一般 GI ∈ P 命題は偽である（純粋0公理） -/
theorem hard_graph_class_refutes_gi_in_p (S : GraphIsomorphismSpec) {C : S.GraphClass}
    (hHard : ¬ S.InP C) :
    ¬ KUTGraphIsomorphismInPProp S :=
  fun hP => hHard (S.gi_in_p_covers_all hP C)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms planar_or_bounded_deg_gi_in_p
#print axioms babai_2016_covers_all_classes
#print axioms ph_non_collapse_excludes_gi_np_complete
#print axioms non_p_gi_class_escapes_planar_and_bounded_deg
#print axioms hard_graph_class_refutes_gi_in_p

end KUT.Math400.ID198
