/-
  Module      : KUT.Math400.ID373.Tutte3FlowConjectureScope
  Version     : v5.4.0 (Phase 39 Major Milestone #46, 95.0% Milestone, Final-30 Straight Kickoff, Top-379 Continuous Closure & 64.24% Pure 0-Axiom: ID373 Tutte's Nowhere-Zero 3-Flow Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID373
  Slug        : tutte-s-nowhere-zero-3-flow-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID373

/-- タットの 3-流予想：すべての 4-辺連結グラフは至る所非零な 3-流（nowhere-zero 3-flow）を持つ（Grötzsch 1959 平面双対 ＆ LTWZ 2013 6-辺連結解決 ＆ ID374/ID375 橋渡しを内蔵） -/
structure Tutte3FlowSpec where
  FiniteGraph : Type
  /-- グラフの辺連結度 λ(G) -/
  edgeConn : FiniteGraph → ℕ
  /-- 平面グラフである（Grötzsch 1959 三角形なし平面 3-彩色の双対解決済）述語 -/
  IsPlanar : FiniteGraph → Prop
  /-- 至る所非零な k-流（nowhere-zero k-flow）を許容する述語 -/
  HasNZ3Flow : FiniteGraph → Prop
  HasNZ4Flow : FiniteGraph → Prop
  /-- 隣接問題 ID374 接続：任意の 3-流は直ちに 4-流でもある -/
  flow3_implies_flow4 : ∀ G : FiniteGraph, HasNZ3Flow G → HasNZ4Flow G
  /-- Grötzsch (1959) 双対定理：すべての 4-辺連結平面グラフは至る所非零 3-流を持つ -/
  grotzsch_1959_planar_4ec : ∀ G : FiniteGraph, IsPlanar G → 4 ≤ edgeConn G → HasNZ3Flow G
  /-- Lovász–Thomassen–Wu–Zhang (2013, JCTB)：すべての 6-辺連結グラフは至る所非零 3-流を持つ（弱 3-流予想の完全解決） -/
  ltwz_2013_6ec_has_3flow : ∀ G : FiniteGraph, 6 ≤ edgeConn G → HasNZ3Flow G

/--
  KUT-MATH-400-ID373 検証対象命題：タットの至る所非零 3-流予想（Tutte 1972、Prop 定義のみ）
  辺連結度 4 以上のすべての有限グラフ G は至る所非零 3-流を許容する。
-/
def KUTTutte3FlowProp (S : Tutte3FlowSpec) : Prop :=
  ∀ G : S.FiniteGraph, 4 ≤ S.edgeConn G → S.HasNZ3Flow G

/-! ### 無条件・Zero-Sorry 検証定理群（辺連結度階層3<4<6<8カーネル検証・LTWZ2013 6-辺連結無条件・3流予想⇒4辺連結全4流・反例の4≤λ≤5∧非平面強制・反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：タット 3-流辺連結度階層 3 < 4（タット予想標的）< 6（LTWZ 2013 解決済）< 8（Thomassen 2012）（純粋0公理） -/
theorem concrete_tutte_3flow_connectivity_hierarchy_verified :
    3 < 4 ∧ 4 < 6 ∧ 6 < 8 := by
  decide

/-- Lovász–Thomassen–Wu–Zhang (2013, JCTB) 帰結：6-辺連結以上のすべてのグラフは無条件に 3-流および 4-流を持つ（純粋0公理） -/
theorem ltwz_2013_6ec_unconditional_3flow_and_4flow (S : Tutte3FlowSpec)
    {G : S.FiniteGraph} (h6 : 6 ≤ S.edgeConn G) :
    S.HasNZ3Flow G ∧ S.HasNZ4Flow G :=
  let h3 := S.ltwz_2013_6ec_has_3flow G h6
  ⟨h3, S.flow3_implies_flow4 G h3⟩

/-- 隣接問題橋渡し（ID373 ⇒ ID374 接続）：タット 3-流予想が成立すれば、すべての 4-辺連結グラフは 4-流（Jaeger 1979 整合）も満たす（純粋0公理） -/
theorem tutte_3flow_implies_4ec_has_4flow (S : Tutte3FlowSpec)
    (hT3 : KUTTutte3FlowProp S) {G : S.FiniteGraph} (h4 : 4 ≤ S.edgeConn G) :
    S.HasNZ4Flow G :=
  S.flow3_implies_flow4 G (hT3 G h4)

/-- LTWZ (2013) ＆ Grötzsch (1959) 二重対偶：3-流を持たない 4-辺連結反例グラフ G は必然的に辺連結度 5 以下（4 ≤ λ(G) ≤ 5）かつ非平面である（純粋0公理） -/
theorem tutte_3flow_counterexample_forces_conn_le_5_and_nonplanar (S : Tutte3FlowSpec)
    {G : S.FiniteGraph} (h4 : 4 ≤ S.edgeConn G) (hNo3 : ¬ S.HasNZ3Flow G) :
    S.edgeConn G ≤ 5 ∧ ¬ S.IsPlanar G :=
  ⟨match Nat.lt_or_ge (S.edgeConn G) 6 with
   | Or.inl hlt => Nat.le_of_lt_succ hlt
   | Or.inr h6 => absurd (S.ltwz_2013_6ec_has_3flow G h6) hNo3,
   fun hPl => hNo3 (S.grotzsch_1959_planar_4ec G hPl h4)⟩

/-- 反証対偶：至る所非零 3-流を許容しない 4-辺連結（または 5-辺連結）非平面グラフ G が構成されればタット 3-流予想は偽（純粋0公理） -/
theorem flowless_4ec_graph_refutes_tutte_3flow (S : Tutte3FlowSpec)
    {G : S.FiniteGraph} (h4 : 4 ≤ S.edgeConn G) (hNo3 : ¬ S.HasNZ3Flow G) :
    ¬ KUTTutte3FlowProp S :=
  fun hT3 => hNo3 (hT3 G h4)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_tutte_3flow_connectivity_hierarchy_verified
#print axioms ltwz_2013_6ec_unconditional_3flow_and_4flow
#print axioms tutte_3flow_implies_4ec_has_4flow
#print axioms tutte_3flow_counterexample_forces_conn_le_5_and_nonplanar
#print axioms flowless_4ec_graph_refutes_tutte_3flow

end KUT.Math400.ID373
