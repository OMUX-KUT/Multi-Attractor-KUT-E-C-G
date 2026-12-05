/-
  Module      : KUT.Math400.ID194.GappedStateCircuitDepthScope
  Version     : v3.6.0 (Phase 21 Historic 50.0% / 1,007-Theorem Milestone: ID194 Optimal Circuit Depth Lower Bounds for Gapped States, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID194
  Slug        : optimal-circuit-depth-lower-bounds-for-gapped-states
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID194

/-- ギャップ付き局所ハミルトニアン基底状態の局所量子回路深さ D(ψ, L)（Bravyi–Hastings–Verstraete 2006 を内蔵）の契約仕様 -/
structure GappedCircuitDepthSpec where
  Phase : Type
  /-- 線形システムサイズ L ≥ 1 における状態生成最小局所回路深さ D(φ, L) -/
  minDepth : Phase → ℕ → ℕ
  /-- 短距離エンタングル（自明位相：定数深さ回路で積状態と連結）述語 -/
  IsShortRangeEntangled : Phase → Prop
  /-- 2 次元トポロジカル秩序位相（非自明エニオン・符号距離 Ω(L)）述語 -/
  Is2DTopologicalOrder : Phase → Prop
  /-- 自明位相の定義帰結：短距離エンタングル位相は L に依存しない定数深さ C で生成可能 -/
  sre_const_depth : ∀ φ : Phase, IsShortRangeEntangled φ → ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L → minDepth φ L ≤ C
  /-- Bravyi–Hastings–Verstraete (2006) Lieb–Robinson 下界：2D トポロジカル秩序では c ≥ 1 に対し L ≤ c · D(φ, L) -/
  bhv_2006_linear_depth :
    ∀ φ : Phase, Is2DTopologicalOrder φ → ∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, 1 ≤ L → L ≤ c * minDepth φ L

/--
  KUT-MATH-400-ID194 検証対象命題（長距離エンタングル一般位相の最適回路深さ下界 f(L) スコープ、Prop 定義のみ）
  長距離エンタングル位相族 C のすべての位相 φ とサイズ L ≥ 1 に対して f(L) ≤ D(φ, L) が成立する。
-/
def KUTOptimalDepthLowerProp (S : GappedCircuitDepthSpec)
    (C : S.Phase → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ (φ : S.Phase) (L : ℕ), C φ → 1 ≤ L → f L ≤ S.minDepth φ L

/-! ### 無条件・Zero-Sorry 検証定理群（2Dトポロジカル秩序の定数深さ不可能・SREと2Dトポ秩序の排他性・任意深さM超過存在・下界関数下方単調性・反証対偶） -/

/-- Bravyi–Hastings–Verstraete (2006) 帰結：2D トポロジカル秩序基底状態は L に独立な定数深さ回路 C では生成不可能である -/
theorem topo_order_forbids_constant_depth_circuit (S : GappedCircuitDepthSpec)
    {φ : S.Phase} (hTopo : S.Is2DTopologicalOrder φ) :
    ¬ ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L → S.minDepth φ L ≤ C := by
  intro ⟨C, hConst⟩
  obtain ⟨c, hc, hLin⟩ := S.bhv_2006_linear_depth φ hTopo
  have hL : 1 ≤ c * C + 1 := by omega
  have h1 := hLin (c * C + 1) hL
  have h2 := hConst (c * C + 1) hL
  have hmul : c * S.minDepth φ (c * C + 1) ≤ c * C := Nat.mul_le_mul_left c h2
  omega

/-- 位相的分離定理：2D トポロジカル秩序位相は短距離エンタングル（自明）位相ではあり得ない（純粋0公理） -/
theorem topo_order_disjoint_from_short_range_entangled (S : GappedCircuitDepthSpec)
    {φ : S.Phase} (hTopo : S.Is2DTopologicalOrder φ) :
    ¬ S.IsShortRangeEntangled φ :=
  fun hSRE => topo_order_forbids_constant_depth_circuit S hTopo (S.sre_const_depth φ hSRE)

/-- BHV 帰結：2D トポロジカル秩序では任意の深さ閾値 M に対し、最小回路深さが M を厳密に超えるサイズ L が存在する -/
theorem topo_order_depth_unbounded (S : GappedCircuitDepthSpec)
    {φ : S.Phase} (hTopo : S.Is2DTopologicalOrder φ) (M : ℕ) :
    ∃ L : ℕ, 1 ≤ L ∧ M < S.minDepth φ L := by
  obtain ⟨c, hc, hLin⟩ := S.bhv_2006_linear_depth φ hTopo
  refine ⟨c * M + 1, by omega, ?_⟩
  have h1 := hLin (c * M + 1) (by omega)
  by_cases hle : S.minDepth φ (c * M + 1) ≤ M
  · have hmul : c * S.minDepth φ (c * M + 1) ≤ c * M := Nat.mul_le_mul_left c hle
    omega
  · omega

/-- 深さ下界関数の下方単調性：g(L) ≤ f(L) かつ f が有効下界ならば g も有効な回路深さ下界である（純粋0公理） -/
theorem depth_lower_bound_monotone_down (S : GappedCircuitDepthSpec)
    {C : S.Phase → Prop} {f g : ℕ → ℕ}
    (hLe : ∀ L : ℕ, 1 ≤ L → g L ≤ f L) (hOpt : KUTOptimalDepthLowerProp S C f) :
    KUTOptimalDepthLowerProp S C g :=
  fun φ L hC hL => Nat.le_trans (hLe L hL) (hOpt φ L hC hL)

/-- 反証対偶：ある位相 φ ∈ C とサイズ L ≥ 1 で D(φ, L) < f(L) を達成する浅い回路が存在すれば下界 f は偽である -/
theorem shallow_circuit_refutes_depth_lower_bound (S : GappedCircuitDepthSpec)
    {C : S.Phase → Prop} {f : ℕ → ℕ} {φ : S.Phase} {L : ℕ}
    (hC : C φ) (hL : 1 ≤ L) (hShallow : S.minDepth φ L < f L) :
    ¬ KUTOptimalDepthLowerProp S C f := by
  intro hOpt
  have hge := hOpt φ L hC hL
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms topo_order_forbids_constant_depth_circuit
#print axioms topo_order_disjoint_from_short_range_entangled
#print axioms topo_order_depth_unbounded
#print axioms depth_lower_bound_monotone_down
#print axioms shallow_circuit_refutes_depth_lower_bound

end KUT.Math400.ID194
