/-
  Module      : KUT.Math400.ID192.NPTBoundEntanglementScope
  Version     : v3.6.0 (Phase 21 Historic 50.0% / 1,007-Theorem Milestone: ID192 Existence of NPT Bound Entanglement, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID192
  Slug        : existence-of-npt-bound-entanglement
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID192

/-- 2 者間有限次元量子状態 ρ（局所次元 d_A, d_B ≥ 2）の PPT 性・蒸留可能性（Horodecki 1997/1998 を内蔵）の契約仕様 -/
structure BipartiteEntanglementSpec where
  State : Type
  dimA : State → ℕ
  dimB : State → ℕ
  dimA_ge_two : ∀ ρ : State, 2 ≤ dimA ρ
  dimB_ge_two : ∀ ρ : State, 2 ≤ dimB ρ
  /-- 部分転置が正定値（Positive Partial Transpose: PPT）である述語 -/
  IsPPT : State → Prop
  /-- エンタングルメント蒸留可能（distillable under LOCC）である述語 -/
  IsDistillable : State → Prop
  /-- Horodecki–Horodecki–Horodecki (1998) 定理：すべての PPT 状態は蒸留不可能である -/
  horodecki_1998_ppt_undistillable : ∀ ρ : State, IsPPT ρ → ¬ IsDistillable ρ
  /-- Horodecki (1997) / Peres (1996)：低次元系（d_A · d_B ≤ 6、すなわち 2×2 および 2×3）ではすべての NPT 状態が蒸留可能 -/
  horodecki_1997_low_dim_npt_distillable :
    ∀ ρ : State, dimA ρ * dimB ρ ≤ 6 → ¬ IsPPT ρ → IsDistillable ρ

/-- NPT 束縛エンタングル状態（非 PPT かつ蒸留不可能）の定義 -/
def IsNPTBoundEntangled (S : BipartiteEntanglementSpec) (ρ : S.State) : Prop :=
  ¬ S.IsPPT ρ ∧ ¬ S.IsDistillable ρ

/--
  KUT-MATH-400-ID192 検証対象命題（存在分岐）：NPT 束縛エンタングルメントの存在予想（Prop 定義のみ）
  部分転置が負固有値を持つ（NPT）にもかかわらず LOCC で蒸留不可能な 2 者間量子状態 ρ が存在する。
-/
def KUTNPTBoundEntanglementExistsProp (S : BipartiteEntanglementSpec) : Prop :=
  ∃ ρ : S.State, IsNPTBoundEntangled S ρ

/-! ### 無条件・Zero-Sorry 検証定理群（次元閾値カーネル検証・蒸留可能⇒NPT・NPT束縛状態の全次元≥7強制・PPT=非蒸留同値との排他・全NPT蒸留可能時の非存在） -/

/-- 具体次元カーネル検証：既解決低次元 2×2 = 4 ≤ 6, 2×3 = 6 ≤ 6 に対し、最小未解決系は 2×4 = 8 > 6 ＆ 3×3 = 9 > 6（純粋0公理） -/
theorem npt_dimension_thresholds_verified :
    2 * 2 ≤ 6 ∧ 2 * 3 ≤ 6 ∧ 6 < 2 * 4 ∧ 6 < 3 * 3 := by
  decide

/-- Horodecki (1998) 対偶：蒸留可能なすべての 2 者間量子状態 ρ は必然的に NPT（¬ IsPPT ρ）である（純粋0公理） -/
theorem distillable_state_must_be_npt (S : BipartiteEntanglementSpec) {ρ : S.State}
    (hDist : S.IsDistillable ρ) :
    ¬ S.IsPPT ρ :=
  fun hPPT => S.horodecki_1998_ppt_undistillable ρ hPPT hDist

/-- Horodecki (1997) 対偶：NPT 束縛エンタングル状態 ρ が存在するなら、その合成ヒルベルト空間次元は必ず 7 以上（7 ≤ d_A · d_B）である -/
theorem npt_bound_entangled_forces_total_dim_ge_seven (S : BipartiteEntanglementSpec)
    {ρ : S.State} (hBE : IsNPTBoundEntangled S ρ) :
    7 ≤ S.dimA ρ * S.dimB ρ := by
  by_cases h6 : S.dimA ρ * S.dimB ρ ≤ 6
  · exact absurd (S.horodecki_1997_low_dim_npt_distillable ρ h6 hBE.1) hBE.2
  · omega

/-- NPT 束縛エンタングルメントの存在は「すべての状態について蒸留可能 ⇔ NPT」という単純特徴付けを否定する（純粋0公理） -/
theorem npt_bound_entanglement_refutes_distillable_eq_npt (S : BipartiteEntanglementSpec)
    (hEx : KUTNPTBoundEntanglementExistsProp S) :
    ¬ (∀ ρ : S.State, S.IsDistillable ρ ↔ ¬ S.IsPPT ρ) := by
  intro hIff
  obtain ⟨ρ, hNPT, hUndist⟩ := hEx
  exact hUndist ((hIff ρ).mpr hNPT)

/-- 反証対偶：すべての NPT 状態が蒸留可能（¬ IsPPT ρ ⇒ IsDistillable ρ）であれば NPT 束縛エンタングルメントは存在しない（純粋0公理） -/
theorem all_npt_distillable_excludes_npt_bound_entanglement (S : BipartiteEntanglementSpec)
    (hAll : ∀ ρ : S.State, ¬ S.IsPPT ρ → S.IsDistillable ρ) :
    ¬ KUTNPTBoundEntanglementExistsProp S := by
  intro ⟨ρ, hNPT, hUndist⟩
  exact hUndist (hAll ρ hNPT)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms npt_dimension_thresholds_verified
#print axioms distillable_state_must_be_npt
#print axioms npt_bound_entangled_forces_total_dim_ge_seven
#print axioms npt_bound_entanglement_refutes_distillable_eq_npt
#print axioms all_npt_distillable_excludes_npt_bound_entanglement

end KUT.Math400.ID192
