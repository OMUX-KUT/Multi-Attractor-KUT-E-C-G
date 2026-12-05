/-
  Module      : KUT.Math400.ID118.RotaBasisConjectureScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID118 Rota's Basis Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID118
  Slug        : rota-s-basis-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID118

/-- 階数 n のマトロイド M における n 個の互いに素な基底族と横断基底分解（Chan 1995 / Geelen–Humphries 2006 を内蔵） -/
structure RotaBasisSpec where
  Matroid : Type
  rank : Matroid → ℕ
  rank_pos : ∀ M : Matroid, 1 ≤ rank M
  /-- n 個の互いに素な基底を n 個の互いに素な横断基底へ再配置可能である述語 -/
  HasFullTransversalDecomp : Matroid → Prop
  /-- 同時構成可能な互いに素な横断基底の最大個数 -/
  maxDisjointTransversals : Matroid → ℕ
  transversal_le_rank : ∀ M : Matroid, maxDisjointTransversals M ≤ rank M
  full_decomp_iff : ∀ M : Matroid, HasFullTransversalDecomp M ↔ maxDisjointTransversals M = rank M
  /-- 舗装マトロイド（paving matroid：Geelen–Humphries 2006 解決済）と低階数 n ≤ 3（Chan 1995 解決済） -/
  IsPaving : Matroid → Prop
  paving_solved : ∀ M : Matroid, IsPaving M → HasFullTransversalDecomp M
  rank_le_three_solved : ∀ M : Matroid, rank M ≤ 3 → HasFullTransversalDecomp M

/--
  KUT-MATH-400-ID118 検証対象命題：ロタの基底予想（1989年、Prop 定義のみ）
  任意の階数 n ≥ 1 のマトロイド M において、n 個の互いに素な基底は n 個の互いに素な横断基底へ分解できる。
-/
def KUTRotaBasisProp (S : RotaBasisSpec) : Prop :=
  ∀ M : S.Matroid, S.HasFullTransversalDecomp M

/-! ### 無条件・Zero-Sorry 検証定理群（最大横断数=階数同値・階数到達性・舗装＆低階数統合・反例非舗装かつ階数≥4強制・反証対偶） -/

/-- ロタの基底予想は「すべてのマトロイドで最大互いに素横断基底数が階数 n に等しい」ことと厳密に同値である（純粋0公理） -/
theorem rota_iff_max_transversals_eq_rank (S : RotaBasisSpec) :
    KUTRotaBasisProp S ↔ (∀ M : S.Matroid, S.maxDisjointTransversals M = S.rank M) :=
  ⟨fun hR M => (S.full_decomp_iff M).mp (hR M),
   fun hEq M => (S.full_decomp_iff M).mpr (hEq M)⟩

/-- ロタの基底予想の下では、すべてのマトロイドで少なくとも階数 n 個の互いに素な横断基底が構成できる（純粋0公理） -/
theorem rota_implies_ge_rank_transversals (S : RotaBasisSpec)
    (hR : KUTRotaBasisProp S) (M : S.Matroid) :
    S.rank M ≤ S.maxDisjointTransversals M :=
  Nat.le_of_eq ((S.full_decomp_iff M).mp (hR M)).symm

/-- 既解決クラス統合：舗装マトロイド（Geelen–Humphries）または階数 n ≤ 3 のマトロイドは無条件にロタ分解を持つ（純粋0公理） -/
theorem paving_or_low_rank_unconditional (S : RotaBasisSpec) {M : S.Matroid}
    (hKnown : S.IsPaving M ∨ S.rank M ≤ 3) :
    S.HasFullTransversalDecomp M := by
  rcases hKnown with hP | h3
  · exact S.paving_solved M hP
  · exact S.rank_le_three_solved M h3

/-- 対偶帰結：ロタの基底予想の反例マトロイド M は、非舗装マトロイドかつ階数 4 以上（4 ≤ rank M）である -/
theorem rota_counterexample_forces_nonpaving_rank_ge_four (S : RotaBasisSpec) {M : S.Matroid}
    (hFail : ¬ S.HasFullTransversalDecomp M) :
    ¬ S.IsPaving M ∧ 4 ≤ S.rank M := by
  refine ⟨fun hP => hFail (S.paving_solved M hP), ?_⟩
  by_cases h3 : S.rank M ≤ 3
  · exact absurd (S.rank_le_three_solved M h3) hFail
  · omega

/-- 反証対偶：最大互いに素横断基底数が階数 n 未満のマトロイド M が 1 つでも存在すればロタの基底予想は偽である -/
theorem strict_transversal_deficit_refutes_rota (S : RotaBasisSpec) {M : S.Matroid}
    (hDef : S.maxDisjointTransversals M < S.rank M) :
    ¬ KUTRotaBasisProp S := by
  intro hR
  have hEq := (S.full_decomp_iff M).mp (hR M)
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms rota_iff_max_transversals_eq_rank
#print axioms rota_implies_ge_rank_transversals
#print axioms paving_or_low_rank_unconditional
#print axioms rota_counterexample_forces_nonpaving_rank_ge_four
#print axioms strict_transversal_deficit_refutes_rota

end KUT.Math400.ID118
