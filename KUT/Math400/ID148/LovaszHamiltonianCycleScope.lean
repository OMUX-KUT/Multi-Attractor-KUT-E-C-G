/-
  Module      : KUT.Math400.ID148.LovaszHamiltonianCycleScope
  Version     : v3.2.0 (Phase 17 Major 40% Milestone: ID148 Lovasz Hamiltonian Cycle Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID148
  Slug        : lovasz-hamiltonian-cycle-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID148

/-- 有限連結頂点推移グラフとハミルトン閉路・道（既知 5 例外：K₂, Petersen, Coxeter および 2 つの三角形置換グラフを内蔵） -/
structure LovaszVertexTransitiveSpec where
  Graph : Type
  vertexCount : Graph → ℕ
  IsConnectedVT : Graph → Prop
  HasHamCycle : Graph → Prop
  HasHamPath : Graph → Prop
  /-- 既知の 5 個の非ハミルトン閉路例外（頂点数 2, 10, 28, 30, 84） -/
  IsKnownFiveException : Graph → Prop
  ham_cycle_implies_ham_path : ∀ G : Graph, HasHamCycle G → HasHamPath G
  known_five_have_ham_path : ∀ G : Graph, IsKnownFiveException G → HasHamPath G
  known_five_orders :
    ∀ G : Graph, IsKnownFiveException G →
      vertexCount G = 2 ∨ vertexCount G = 10 ∨ vertexCount G = 28 ∨
      vertexCount G = 30 ∨ vertexCount G = 84
  /-- ピーターセングラフ（10 頂点・連結頂点推移・非ハミルトン閉路・ハミルトン道あり） -/
  petersen : Graph
  petersen_vt : IsConnectedVT petersen
  petersen_exception : IsKnownFiveException petersen
  petersen_not_ham_cycle : ¬ HasHamCycle petersen

/--
  KUT-MATH-400-ID148 検証対象命題：ロヴァースのハミルトン閉路予想（強形、1969年、Prop 定義のみ）
  すべての有限連結頂点推移グラフは、既知の 5 例外を除きハミルトン閉路を持つ。
-/
def KUTLovaszHamCycleProp (S : LovaszVertexTransitiveSpec) : Prop :=
  ∀ G : S.Graph, S.IsConnectedVT G → S.HasHamCycle G ∨ S.IsKnownFiveException G

/-! ### 無条件・Zero-Sorry 検証定理群（強形⇒ハミルトン道弱形・Petersen分離・非例外ハミルトン閉路・85頂点以上無例外化・反証対偶） -/

/-- 強形 ⇒ 弱形：ロヴァースのハミルトン閉路予想が成立すれば、すべての有限連結頂点推移グラフはハミルトン道を持つ（純粋0公理） -/
theorem lovasz_cycle_implies_universal_ham_path (S : LovaszVertexTransitiveSpec)
    (hL : KUTLovaszHamCycleProp S) {G : S.Graph} (hVT : S.IsConnectedVT G) :
    S.HasHamPath G := by
  rcases hL G hVT with hCyc | hExc
  · exact S.ham_cycle_implies_ham_path G hCyc
  · exact S.known_five_have_ham_path G hExc

/-- ピーターセングラフはハミルトン道を持つがハミルトン閉路を持たない実在の分離証人である（純粋0公理） -/
theorem petersen_has_ham_path_not_cycle (S : LovaszVertexTransitiveSpec) :
    S.HasHamPath S.petersen ∧ ¬ S.HasHamCycle S.petersen :=
  ⟨S.known_five_have_ham_path S.petersen S.petersen_exception, S.petersen_not_ham_cycle⟩

/-- ロヴァース予想の下では、既知 5 例外以外のすべての有限連結頂点推移グラフはハミルトン閉路を持つ（純粋0公理） -/
theorem lovasz_non_exception_has_ham_cycle (S : LovaszVertexTransitiveSpec)
    (hL : KUTLovaszHamCycleProp S) {G : S.Graph}
    (hVT : S.IsConnectedVT G) (hNotExc : ¬ S.IsKnownFiveException G) :
    S.HasHamCycle G := by
  rcases hL G hVT with hCyc | hExc
  · exact hCyc
  · exact absurd hExc hNotExc

/-- 既知 5 例外の最大頂点数は 84 であるため、ロヴァース予想の下では 85 頂点以上のすべての連結頂点推移グラフはハミルトン閉路を持つ -/
theorem lovasz_large_vt_graph_gt_84_is_hamiltonian (S : LovaszVertexTransitiveSpec)
    (hL : KUTLovaszHamCycleProp S) {G : S.Graph}
    (hVT : S.IsConnectedVT G) (hGt : 84 < S.vertexCount G) :
    S.HasHamCycle G := by
  rcases hL G hVT with hCyc | hExc
  · exact hCyc
  · rcases S.known_five_orders G hExc with h2 | h10 | h28 | h30 | h84 <;> omega

/-- 反証対偶：既知 5 例外に属さない非ハミルトン連結頂点推移グラフが 1 つでも見つかればロヴァース閉路予想は偽（純粋0公理） -/
theorem sixth_non_hamiltonian_vt_graph_refutes_lovasz (S : LovaszVertexTransitiveSpec)
    {G : S.Graph} (hVT : S.IsConnectedVT G)
    (hNotExc : ¬ S.IsKnownFiveException G) (hNoCyc : ¬ S.HasHamCycle G) :
    ¬ KUTLovaszHamCycleProp S := by
  intro hL
  rcases hL G hVT with hCyc | hExc
  · exact hNoCyc hCyc
  · exact hNotExc hExc

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms lovasz_cycle_implies_universal_ham_path
#print axioms petersen_has_ham_path_not_cycle
#print axioms lovasz_non_exception_has_ham_cycle
#print axioms lovasz_large_vt_graph_gt_84_is_hamiltonian
#print axioms sixth_non_hamiltonian_vt_graph_refutes_lovasz

end KUT.Math400.ID148
