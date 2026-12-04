/-
  Module      : KUT.Math400.ID100.BQPvsNPScope
  Version     : v2.5.0 (Cross-Domain Frontier [Quantum Complexity]: ID100 BQP versus NP Relationship Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID100
  Slug        : bqp-versus-np-relationship-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID100

/-- 量子多項式時間クラス BQP と古典計算量階層（P ⊆ BPP ⊆ BQP ⊆ PSPACE ＆ P ⊆ NP ⊆ PSPACE）の契約仕様 -/
structure QuantumClassHierarchySpec where
  Lang : Type
  InP : Lang → Prop
  InBPP : Lang → Prop
  InBQP : Lang → Prop
  InNP : Lang → Prop
  InPSPACE : Lang → Prop
  p_subset_bpp : ∀ L : Lang, InP L → InBPP L
  bpp_subset_bqp : ∀ L : Lang, InBPP L → InBQP L
  p_subset_np : ∀ L : Lang, InP L → InNP L
  /-- Bernstein–Vazirani (1997) 上界：BQP ⊆ PSPACE -/
  bqp_subset_pspace : ∀ L : Lang, InBQP L → InPSPACE L
  np_subset_pspace : ∀ L : Lang, InNP L → InPSPACE L

/-- 包含候補 1：NP ⊆ BQP（量子計算機で全 NP 問題が多項式時間可解） -/
def NPSubsetBQPProp (S : QuantumClassHierarchySpec) : Prop :=
  ∀ L : S.Lang, S.InNP L → S.InBQP L

/-- 包含候補 2：BQP ⊆ NP -/
def BQPSubsetNPProp (S : QuantumClassHierarchySpec) : Prop :=
  ∀ L : S.Lang, S.InBQP L → S.InNP L

/--
  KUT-MATH-400-ID100 検証対象命題（標準予想）：BQP と NP の比較不能性（NP ⊈ BQP かつ BQP ⊈ NP、Prop 定義のみ）
-/
def KUTBQPIncomparableWithNPProp (S : QuantumClassHierarchySpec) : Prop :=
  ¬ NPSubsetBQPProp S ∧ ¬ BQPSubsetNPProp S

/-! ### 無条件・Zero-Sorry 検証定理群（P⊆BQP∩PSPACE・P=NP⇒NP⊆BQP・BQP⊄NP⇒P≠PSPACE・比較不能⇒BQP≠NP・反証対偶、全5定理純粋0公理） -/

/-- 基本包含鎖 P ⊆ BPP ⊆ BQP ⊆ PSPACE より、任意の L ∈ P は BQP と PSPACE の双方に属する（純粋0公理） -/
theorem p_contained_in_bqp_and_pspace (S : QuantumClassHierarchySpec) {L : S.Lang}
    (hP : S.InP L) :
    S.InBQP L ∧ S.InPSPACE L :=
  let hBQP := S.bpp_subset_bqp L (S.p_subset_bpp L hP)
  ⟨hBQP, S.bqp_subset_pspace L hBQP⟩

/-- もし P = NP ならば、P ⊆ BQP を経由して直ちに NP ⊆ BQP が従う（純粋0公理） -/
theorem p_eq_np_implies_np_subset_bqp (S : QuantumClassHierarchySpec)
    (hPNP : ∀ L : S.Lang, S.InNP L → S.InP L) :
    NPSubsetBQPProp S :=
  fun L hNP => S.bpp_subset_bqp L (S.p_subset_bpp L (hPNP L hNP))

/-- 計算量分離障壁：BQP に属するが NP に属さない言語が存在すれば（BQP ⊄ NP の証人）、直ちに P ≠ PSPACE が従う（純粋0公理） -/
theorem bqp_outside_np_witness_implies_p_neq_pspace (S : QuantumClassHierarchySpec)
    {L : S.Lang} (hBQP : S.InBQP L) (hNotNP : ¬ S.InNP L) :
    ¬ (∀ X : S.Lang, S.InPSPACE X → S.InP X) :=
  fun hEq => hNotNP (S.p_subset_np L (hEq L (S.bqp_subset_pspace L hBQP)))

/-- 比較不能性予想が成立すれば、BQP と NP は一致しない（BQP ≠ NP、純粋0公理） -/
theorem incomparability_excludes_bqp_eq_np (S : QuantumClassHierarchySpec)
    (hInc : KUTBQPIncomparableWithNPProp S) :
    ¬ (∀ L : S.Lang, S.InBQP L ↔ S.InNP L) :=
  fun hEq => hInc.1 (fun L hNP => (hEq L).mpr hNP)

/-- 反証対偶：NP ⊆ BQP（量子計算機による NP 完全問題多項式解法）が成立すれば BQP・NP 比較不能性予想は偽（純粋0公理） -/
theorem np_subset_bqp_refutes_incomparability (S : QuantumClassHierarchySpec)
    (hSub : NPSubsetBQPProp S) :
    ¬ KUTBQPIncomparableWithNPProp S :=
  fun hInc => hInc.1 hSub

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms p_contained_in_bqp_and_pspace
#print axioms p_eq_np_implies_np_subset_bqp
#print axioms bqp_outside_np_witness_implies_p_neq_pspace
#print axioms incomparability_excludes_bqp_eq_np
#print axioms np_subset_bqp_refutes_incomparability

end KUT.Math400.ID100
