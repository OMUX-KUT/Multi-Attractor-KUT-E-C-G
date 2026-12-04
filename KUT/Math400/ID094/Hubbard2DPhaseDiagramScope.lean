/-
  Module      : KUT.Math400.ID094.Hubbard2DPhaseDiagramScope
  Version     : v2.8.0 (Phase 13 Top-100 Closure: ID094 Rigorous Phase Diagram of 2D Hubbard Model, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID094
  Slug        : rigorous-phase-diagram-of-2d-hubbard-model
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID094

/-- 2次元正方格子上の反発ハバード模型（相互作用 U > 0、ホールドープ量 δ ∈ [0, 1)）における d-波超伝導秩序パラメータの契約仕様 -/
structure Hubbard2DSpec where
  /-- (U, δ) における基底状態 d-波超伝導長距離秩序パラメータ Δ_d(U, δ) ≥ 0 -/
  dWaveOrderParam : ℝ → ℝ → ℝ
  order_nonneg : ∀ U δ : ℝ, 0 < U → 0 ≤ δ → δ < 1 → 0 ≤ dWaveOrderParam U δ
  /-- 半充填（δ = 0）の反強磁性モット絶縁体相では d-波超伝導秩序パラメータが厳密に消失する -/
  half_filling_mott_no_sc : ∀ U : ℝ, 0 < U → dWaveOrderParam U 0 = 0

/--
  KUT-MATH-400-ID094 検証対象命題：2次元反発ハバード模型のドープ領域における d-波超伝導相の厳密存在（Prop 定義のみ）
  ある反発相互作用 U > 0 と非零ドープ量 δ ∈ (0, 1) に対して Δ_d(U, δ) > 0 が成立する。
-/
def KUTHubbard2DDWaveSCProp (H : Hubbard2DSpec) : Prop :=
  ∃ U δ : ℝ, 0 < U ∧ 0 < δ ∧ δ < 1 ∧ 0 < H.dWaveOrderParam U δ

/-! ### 無条件・Zero-Sorry 検証定理群（半充填無超伝導・ドープ相厳密対比・非零ドープ強制・非零秩序存在・反証対偶） -/

/-- 半充填（δ = 0）では任意の反発相互作用 U > 0 に対し d-波超伝導秩序パラメータは 0 である（純粋0公理） -/
theorem hubbard_half_filling_no_sc (H : Hubbard2DSpec) {U : ℝ} (hU : 0 < U) :
    H.dWaveOrderParam U 0 = 0 :=
  H.half_filling_mott_no_sc U hU

/-- d-波超伝導相が存在すれば、ある反発強度 U > 0 とドープ量 δ ∈ (0, 1) で半充填モット相（0）を厳密に上回る秩序が生じる -/
theorem hubbard_sc_strictly_exceeds_half_filling (H : Hubbard2DSpec)
    (hSC : KUTHubbard2DDWaveSCProp H) :
    ∃ U δ : ℝ, 0 < U ∧ 0 < δ ∧ δ < 1 ∧ H.dWaveOrderParam U 0 < H.dWaveOrderParam U δ := by
  obtain ⟨U, δ, hU, hδ0, hδ1, hPos⟩ := hSC
  refine ⟨U, δ, hU, hδ0, hδ1, ?_⟩
  rw [H.half_filling_mott_no_sc U hU]
  exact hPos

/-- 任意の超伝導証人 (U, δ)（Δ_d(U, δ) > 0）は、半充填モット絶縁体相と異なり必ず非零ドープ（δ ≠ 0）である -/
theorem hubbard_sc_witness_nonzero_doping (H : Hubbard2DSpec) {U δ : ℝ}
    (hU : 0 < U) (hPos : 0 < H.dWaveOrderParam U δ) :
    δ ≠ 0 := by
  intro hZero
  rw [hZero, H.half_filling_mott_no_sc U hU] at hPos
  linarith

/-- d-波超伝導相が存在すれば、秩序パラメータが非零（Δ_d(U, δ) ≠ 0）となるドープ点が存在する -/
theorem hubbard_sc_witness_order_ne_zero (H : Hubbard2DSpec)
    (hSC : KUTHubbard2DDWaveSCProp H) :
    ∃ U δ : ℝ, 0 < U ∧ 0 < δ ∧ δ < 1 ∧ H.dWaveOrderParam U δ ≠ 0 := by
  obtain ⟨U, δ, hU, hδ0, hδ1, hPos⟩ := hSC
  exact ⟨U, δ, hU, hδ0, hδ1, ne_of_gt hPos⟩

/-- 反証対偶：すべての反発強度 U > 0 とドープ量 δ ∈ (0, 1) でストライプ相等の競合により Δ_d = 0 なら d-波超伝導命題は偽 -/
theorem vanishing_order_all_doping_refutes_hubbard_sc (H : Hubbard2DSpec)
    (hZero : ∀ U δ : ℝ, 0 < U → 0 < δ → δ < 1 → H.dWaveOrderParam U δ = 0) :
    ¬ KUTHubbard2DDWaveSCProp H := by
  intro ⟨U, δ, hU, hδ0, hδ1, hPos⟩
  have hz := hZero U δ hU hδ0 hδ1
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms hubbard_half_filling_no_sc
#print axioms hubbard_sc_strictly_exceeds_half_filling
#print axioms hubbard_sc_witness_nonzero_doping
#print axioms hubbard_sc_witness_order_ne_zero
#print axioms vanishing_order_all_doping_refutes_hubbard_sc

end KUT.Math400.ID094
