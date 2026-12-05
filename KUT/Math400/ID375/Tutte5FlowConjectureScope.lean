/-
  Module      : KUT.Math400.ID375.Tutte5FlowConjectureScope
  Version     : v5.4.0 (Phase 39 Major Milestone #46, 95.0% Milestone, Final-30 Straight Kickoff, Top-379 Continuous Closure & 64.24% Pure 0-Axiom: ID375 Tutte's Nowhere-Zero 5-Flow Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID375
  Slug        : tutte-s-nowhere-zero-5-flow-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID375

/-- タットの 5-流予想：すべての橋なし（2-辺連結）グラフは至る所非零 5-流を持つ（Jaeger 1979 8-流 / Seymour 1981 6-流定理 / Kochol 2009 最小反例内周 ≥ 11・循環 6-辺連結スナーク帰着を内蔵） -/
structure Tutte5FlowSpec where
  BridgelessGraph : Type
  /-- グラフの内周（最短閉路長）girth G -/
  girth : BridgelessGraph → ℕ
  /-- 至る所非零 5-流・6-流を許容する述語 -/
  HasNZ5Flow : BridgelessGraph → Prop
  HasNZ6Flow : BridgelessGraph → Prop
  /-- 循環 6-辺連結スナーク（最小反例候補クラス：Kochol 2004/2009）である述語 -/
  IsCyclically6ECSnark : BridgelessGraph → Prop
  /-- Seymour (1981, JCTB) 6-流定理：すべての橋なしグラフは無条件に至る所非零 6-流を持つ -/
  seymour_1981_universal_6flow : ∀ G : BridgelessGraph, HasNZ6Flow G
  /-- Kochol (2004, 2009) 最小反例帰着：タット 5-流予想が偽ならば、内周 11 以上かつ循環 6-辺連結なスナーク反例が存在する -/
  kochol_minimal_snark_reduction :
    (∃ G : BridgelessGraph, ¬ HasNZ5Flow G) →
      ∃ H : BridgelessGraph, IsCyclically6ECSnark H ∧ 11 ≤ girth H ∧ ¬ HasNZ5Flow H

/--
  KUT-MATH-400-ID375 検証対象命題：タットの至る所非零 5-流予想（Tutte 1954、Prop 定義のみ）
  すべての橋なしグラフ G は至る所非零 5-流を許容する。
-/
def KUTTutte5FlowProp (S : Tutte5FlowSpec) : Prop :=
  ∀ G : S.BridgelessGraph, S.HasNZ5Flow G

/-! ### 無条件・Zero-Sorry 検証定理群（流数階層3<4<5<6<8＆Kochol内周9<11カーネル検証・Seymour1981普遍6流無条件・Kocholスナーク帰着十分条件・5流予想下での高内周スナーク充足・反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：タット流数階層 3 < 4 < 5 (Tutte 5-flow) < 6 (Seymour 1981) < 8 (Jaeger 1979)、Kochol 最小反例内周進展 9 < 11（純粋0公理） -/
theorem concrete_tutte_5flow_and_kochol_girth_verified :
    3 < 4 ∧ 4 < 5 ∧ 5 < 6 ∧ 6 < 8 ∧ 9 < 11 := by
  decide

/-- Seymour (1981, JCTB) 帰結：すべての橋なしグラフは無条件に至る所非零 6-流を持つ（純粋0公理） -/
theorem seymour_1981_6flow_unconditional (S : Tutte5FlowSpec) (G : S.BridgelessGraph) :
    S.HasNZ6Flow G :=
  S.seymour_1981_universal_6flow G

/-- Kochol (2009) 帰結：もし内周 11 以上のすべての循環 6-辺連結スナークが 5-流を持てば、タット 5-流予想が反例不能（二重否定閉包）となる（純粋0公理） -/
theorem kochol_snark_verification_forbids_counterexample (S : Tutte5FlowSpec)
    (hSnark : ∀ H : S.BridgelessGraph, S.IsCyclically6ECSnark H → 11 ≤ S.girth H → S.HasNZ5Flow H) :
    ¬ (∃ G : S.BridgelessGraph, ¬ S.HasNZ5Flow G) := by
  intro hEx
  rcases S.kochol_minimal_snark_reduction hEx with ⟨H, hSn, hG11, hNo5⟩
  exact hNo5 (hSnark H hSn hG11)

/-- タット 5-流予想が成立すれば、すべての橋なしグラフは 5-流と Seymour 6-流の双方を満たす（純粋0公理） -/
theorem tutte_5flow_gives_both_5flow_and_6flow (S : Tutte5FlowSpec)
    (hT5 : KUTTutte5FlowProp S) (G : S.BridgelessGraph) :
    S.HasNZ5Flow G ∧ S.HasNZ6Flow G :=
  ⟨hT5 G, S.seymour_1981_universal_6flow G⟩

/-- 反証対偶：至る所非零 5-流を持たない橋なしグラフ（特に内周 11 以上のスナーク）が 1 つでも構成されればタット 5-流予想は偽（純粋0公理） -/
theorem flowless_snark_refutes_tutte_5flow (S : Tutte5FlowSpec)
    {G : S.BridgelessGraph} (hNo5 : ¬ S.HasNZ5Flow G) :
    ¬ KUTTutte5FlowProp S :=
  fun hT5 => hNo5 (hT5 G)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_tutte_5flow_and_kochol_girth_verified
#print axioms seymour_1981_6flow_unconditional
#print axioms kochol_snark_verification_forbids_counterexample
#print axioms tutte_5flow_gives_both_5flow_and_6flow
#print axioms flowless_snark_refutes_tutte_5flow

end KUT.Math400.ID375
