/-
  Module      : KUT.Math400.ID097.ValiantVPvsVNPScope
  Version     : v2.5.0 (Cross-Domain Frontier [Algebraic Complexity]: ID097 Valiant's VP versus VNP Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID097
  Slug        : valiant-s-vp-versus-vnp-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID097

/-- Valiant (1979) 代数的計算量クラス VP・VNP とパーマネント多項式族の VNP-完全性契約仕様 -/
structure AlgebraicComplexitySpec where
  PolyFamily : Type
  InVP : PolyFamily → Prop
  InVNP : PolyFamily → Prop
  /-- 基本包含：VP ⊆ VNP -/
  vp_subset_vnp : ∀ f : PolyFamily, InVP f → InVNP f
  /-- パーマネント多項式族 perm_n -/
  permanent : PolyFamily
  permanent_in_vnp : InVNP permanent
  /-- Valiant (1979) 定理（標数 ≠ 2）：パーマネントが VP に属すれば VNP ⊆ VP -/
  permanent_vnp_complete : InVP permanent → ∀ f : PolyFamily, InVNP f → InVP f

/-- 代数的崩壊命題 VP = VNP -/
def VPEqVNPProp (S : AlgebraicComplexitySpec) : Prop :=
  ∀ f : S.PolyFamily, S.InVP f ↔ S.InVNP f

/--
  KUT-MATH-400-ID097 検証対象命題：ヴァリアントの VP ≠ VNP 予想（Prop 定義のみ）
  VNP に属するが VP に属さない多項式族が存在する。
-/
def KUTVPNeqVNPProp (S : AlgebraicComplexitySpec) : Prop :=
  ∃ f : S.PolyFamily, S.InVNP f ∧ ¬ S.InVP f

/-! ### 無条件・Zero-Sorry 検証定理群（包含同値・パーマネント完全性同値・分離双方向・反証対偶、全5定理純粋0公理） -/

/-- 基本包含 VP ⊆ VNP の下で、VP = VNP は VNP ⊆ VP と厳密に同値である（純粋0公理） -/
theorem vp_eq_vnp_iff_vnp_subset_vp (S : AlgebraicComplexitySpec) :
    VPEqVNPProp S ↔ (∀ f : S.PolyFamily, S.InVNP f → S.InVP f) :=
  ⟨fun hEq f hf => (hEq f).mpr hf, fun hSub f => ⟨S.vp_subset_vnp f, hSub f⟩⟩

/-- Valiant (1979) 完全性還元：VP = VNP は「パーマネント多項式族が VP に属する」と厳密に同値である（純粋0公理） -/
theorem vp_eq_vnp_iff_permanent_in_vp (S : AlgebraicComplexitySpec) :
    VPEqVNPProp S ↔ S.InVP S.permanent :=
  ⟨fun hEq => (hEq S.permanent).mpr S.permanent_in_vnp,
   fun hPerm f => ⟨S.vp_subset_vnp f, S.permanent_vnp_complete hPerm f⟩⟩

/-- パーマネントが VP に属さなければ、直ちに VP ≠ VNP が従う（純粋0公理） -/
theorem permanent_not_in_vp_implies_vp_neq_vnp (S : AlgebraicComplexitySpec)
    (hNotVP : ¬ S.InVP S.permanent) :
    KUTVPNeqVNPProp S :=
  ⟨S.permanent, S.permanent_in_vnp, hNotVP⟩

/-- 逆に VP ≠ VNP が成立すれば、VNP-完全性によりパーマネントは VP に属し得ない（純粋0公理） -/
theorem vp_neq_vnp_implies_permanent_not_in_vp (S : AlgebraicComplexitySpec)
    (hSep : KUTVPNeqVNPProp S) :
    ¬ S.InVP S.permanent := by
  intro hPerm
  obtain ⟨f, hfVNP, hfNotVP⟩ := hSep
  exact hfNotVP (S.permanent_vnp_complete hPerm f hfVNP)

/-- 反証対偶：パーマネントを計算する多項式サイズ算術回路族が構成されれば VP ≠ VNP 予想は偽である（純粋0公理） -/
theorem permanent_in_vp_refutes_vp_neq_vnp (S : AlgebraicComplexitySpec)
    (hPerm : S.InVP S.permanent) :
    ¬ KUTVPNeqVNPProp S :=
  fun hSep => vp_neq_vnp_implies_permanent_not_in_vp S hSep hPerm

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms vp_eq_vnp_iff_vnp_subset_vp
#print axioms vp_eq_vnp_iff_permanent_in_vp
#print axioms permanent_not_in_vp_implies_vp_neq_vnp
#print axioms vp_neq_vnp_implies_permanent_not_in_vp
#print axioms permanent_in_vp_refutes_vp_neq_vnp

end KUT.Math400.ID097
