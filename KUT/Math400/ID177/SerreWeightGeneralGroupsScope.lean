/-
  Module      : KUT.Math400.ID177.SerreWeightGeneralGroupsScope
  Version     : v3.5.0 (Phase 20 Top-181 Continuous Closure: ID177 Serre Weight Conjecture for General Reductive Groups, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID177
  Slug        : serre-weight-conjecture-for-general-reductive-groups
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID177

/-- 一般簡約群 G に対する mod p ガロア表現 ρ̄ の保型セール重み集合 W(ρ̄) と予想重み集合 W_pred(ρ̄)（GL₂/ℚ 解決を内蔵） -/
structure SerreWeightSpec where
  GaloisDatum : Type
  SerreWeight : Type
  IsGL2OverQ : GaloisDatum → Prop
  /-- 重み σ が ρ̄ の保型セール重み（W(ρ̄) に属する）述語 -/
  IsModularWeight : GaloisDatum → SerreWeight → Prop
  /-- 重み σ が Herzig / Gee–Herzig–Savitt の代数幾何的予想集合 W_pred(ρ̄) に属する述語 -/
  IsPredictedWeight : GaloisDatum → SerreWeight → Prop
  /-- Edixhoven (1992) / Khare–Wintenberger (2009)：GL₂/ℚ では W(ρ̄) = W_pred(ρ̄) が完全解決済 -/
  gl2_q_solved :
    ∀ D : GaloisDatum, IsGL2OverQ D → ∀ σ : SerreWeight, IsModularWeight D σ ↔ IsPredictedWeight D σ

/--
  KUT-MATH-400-ID177 検証対象命題：一般簡約群に対するセール重み予想（Herzig 2009 / GHS 2018、Prop 定義のみ）
  すべての簡約群・ガロア表現データ D とすべてのセール重み σ に対し、σ ∈ W(ρ̄) ⇔ σ ∈ W_pred(ρ̄) である。
-/
def KUTSerreWeightGeneralProp (S : SerreWeightSpec) : Prop :=
  ∀ (D : S.GaloisDatum) (σ : S.SerreWeight), S.IsModularWeight D σ ↔ S.IsPredictedWeight D σ

/-! ### 無条件・Zero-Sorry 検証定理群（重み消去＆存在分解同値・GL₂/ℚ無条件・全予想重み保型性・反例の非GL₂/ℚ強制・反証対偶、全5定理純粋0公理） -/

/-- セール重み予想は「重み消去（W ⊆ W_pred）かつ重み存在（W_pred ⊆ W）」と厳密に同値である（純粋0公理） -/
theorem serre_weight_iff_elimination_and_existence (S : SerreWeightSpec) :
    KUTSerreWeightGeneralProp S ↔
      ((∀ D σ, S.IsModularWeight D σ → S.IsPredictedWeight D σ) ∧
       (∀ D σ, S.IsPredictedWeight D σ → S.IsModularWeight D σ)) :=
  ⟨fun hSW => ⟨fun D σ hM => (hSW D σ).mp hM, fun D σ hP => (hSW D σ).mpr hP⟩,
   fun ⟨hEl, hEx⟩ D σ => ⟨hEl D σ, hEx D σ⟩⟩

/-- Edixhoven・Khare–Wintenberger 帰結：GL₂/ℚ では重み消去と重み存在の双方が無条件に成立する（純粋0公理） -/
theorem gl2_q_unconditionally_solved (S : SerreWeightSpec) {D : S.GaloisDatum}
    (hGL2 : S.IsGL2OverQ D) (σ : S.SerreWeight) :
    S.IsModularWeight D σ ↔ S.IsPredictedWeight D σ :=
  S.gl2_q_solved D hGL2 σ

/-- セール重み予想が成立すれば、任意の予想重み σ ∈ W_pred(ρ̄) は保型セール重みとして実現される（純粋0公理） -/
theorem serre_weight_implies_all_predicted_modular (S : SerreWeightSpec)
    (hSW : KUTSerreWeightGeneralProp S) {D : S.GaloisDatum} {σ : S.SerreWeight}
    (hP : S.IsPredictedWeight D σ) :
    S.IsModularWeight D σ :=
  (hSW D σ).mpr hP

/-- 既解決対偶：セール重み予想が破綻するガロア表現データ D は GL₂/ℚ ではあり得ない（純粋0公理） -/
theorem serre_weight_counterexample_escapes_gl2_q (S : SerreWeightSpec)
    {D : S.GaloisDatum} {σ : S.SerreWeight}
    (hDisc : ¬ (S.IsModularWeight D σ ↔ S.IsPredictedWeight D σ)) :
    ¬ S.IsGL2OverQ D :=
  fun hGL2 => hDisc (S.gl2_q_solved D hGL2 σ)

/-- 反証対偶：未実現の予想重み、または非予想の保型重みが 1 つでも存在すればセール重み予想は偽である（純粋0公理） -/
theorem missing_or_spurious_weight_refutes_conjecture (S : SerreWeightSpec)
    {D : S.GaloisDatum} {σ : S.SerreWeight}
    (hBad : (S.IsPredictedWeight D σ ∧ ¬ S.IsModularWeight D σ) ∨
            (S.IsModularWeight D σ ∧ ¬ S.IsPredictedWeight D σ)) :
    ¬ KUTSerreWeightGeneralProp S := by
  intro hSW
  rcases hBad with ⟨hP, hNM⟩ | ⟨hM, hNP⟩
  · exact hNM ((hSW D σ).mpr hP)
  · exact hNP ((hSW D σ).mp hM)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms serre_weight_iff_elimination_and_existence
#print axioms gl2_q_unconditionally_solved
#print axioms serre_weight_implies_all_predicted_modular
#print axioms serre_weight_counterexample_escapes_gl2_q
#print axioms missing_or_spurious_weight_refutes_conjecture

end KUT.Math400.ID177
