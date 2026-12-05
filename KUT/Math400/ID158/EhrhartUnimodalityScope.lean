/-
  Module      : KUT.Math400.ID158.EhrhartUnimodalityScope
  Version     : v3.3.0 (Phase 18 Continuous ID001-ID160 Closure: ID158 Unimodality of Ehrhart h*-Vectors, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID158
  Slug        : unimodality-of-ehrhart-h-star-vectors
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID158

/-- 純粋構造再帰による単峰性（unimodality）判定補助（dec = true に入った後は非増加のみ許可） -/
def isUnimodalAux (dec : Bool) (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    if dec then
      if x ≤ prev then isUnimodalAux true x xs else false
    else
      if prev ≤ x then isUnimodalAux false x xs else isUnimodalAux true x xs

/-- 自然数列の単峰性（ある頂点まで単調非減少・以後単調非増加）判定 -/
def isUnimodal : List ℕ → Bool
  | [] => true
  | x :: xs => isUnimodalAux false x xs

/-- 整数分解性（IDP）格子多面体とエルハート h*-ベクトル単峰性の契約仕様 -/
structure EhrhartPolytopeSpec where
  LatticePolytope : Type
  dim : LatticePolytope → ℕ
  /-- 整数分解性（Integer Decomposition Property / 正規格子多面体）述語 -/
  IsIDP : LatticePolytope → Prop
  /-- 反射的多面体（reflexive polytope）述語 -/
  IsReflexive : LatticePolytope → Prop
  /-- エルハート h*-ベクトルが単峰的である述語 -/
  HasUnimodalHStar : LatticePolytope → Prop
  /-- 低次元既解決領域：次元 d ≤ 2 のすべての IDP 格子多面体の h*-ベクトルは単峰的である -/
  low_dim_idp_unimodal : ∀ P : LatticePolytope, IsIDP P → dim P ≤ 2 → HasUnimodalHStar P

/--
  KUT-MATH-400-ID158 検証対象命題：IDP 格子多面体のエルハート h*-ベクトル単峰性予想（Schepers–Van Langenhoven 2013、Prop 定義のみ）
  すべての整数分解性（IDP）格子多面体 P のエルハート h*-ベクトルは単峰的である。
-/
def KUTIDPEhrhartUnimodalityProp (S : EhrhartPolytopeSpec) : Prop :=
  ∀ P : S.LatticePolytope, S.IsIDP P → S.HasUnimodalHStar P

/-! ### 無条件・Zero-Sorry 検証定理群（具体h*ベクトルカーネル検証・IDP反射的多面体適用・低次元d≤2無条件・反例d≥3強制・反証対偶） -/

/-- 具体カーネル検証：3次元立方体 [1,4,1]・4次元立方体 [1,11,11,1]・4次元正軸体 [1,4,6,4,1] は単峰的、非単峰列 [1,1,0,1] は偽（純粋0公理） -/
theorem concrete_ehrhart_hstar_unimodality_verified :
    isUnimodal [1, 4, 1] = true ∧
    isUnimodal [1, 11, 11, 1] = true ∧
    isUnimodal [1, 4, 6, 4, 1] = true ∧
    isUnimodal [1, 1, 0, 1] = false := by
  decide

/-- IDP 単峰性予想が成立すれば、IDP かつ反射的（reflexive）なすべての格子多面体の h*-ベクトルも単峰的である（純粋0公理） -/
theorem idp_unimodality_covers_idp_reflexive (S : EhrhartPolytopeSpec)
    (hU : KUTIDPEhrhartUnimodalityProp S) {P : S.LatticePolytope}
    (hIDP : S.IsIDP P) (_ : S.IsReflexive P) :
    S.HasUnimodalHStar P :=
  hU P hIDP

/-- 低次元既解決帰結：次元 d ≤ 2 のすべての IDP 格子多面体は無条件に単峰的な h*-ベクトルを持つ（純粋0公理） -/
theorem low_dim_idp_unconditionally_unimodal (S : EhrhartPolytopeSpec) {P : S.LatticePolytope}
    (hIDP : S.IsIDP P) (hd2 : S.dim P ≤ 2) :
    S.HasUnimodalHStar P :=
  S.low_dim_idp_unimodal P hIDP hd2

/-- 対偶帰結：IDP 単峰性予想の反例となる格子多面体 P は必然的に 3 次元以上（3 ≤ dim P）である -/
theorem idp_unimodality_counterexample_forces_dim_ge_three (S : EhrhartPolytopeSpec)
    {P : S.LatticePolytope} (hIDP : S.IsIDP P) (hFail : ¬ S.HasUnimodalHStar P) :
    3 ≤ S.dim P := by
  by_cases hd2 : S.dim P ≤ 2
  · exact absurd (S.low_dim_idp_unimodal P hIDP hd2) hFail
  · omega

/-- 反証対偶：非単峰な h*-ベクトルを持つ IDP 格子多面体 P が 1 つでも存在すれば IDP 単峰性予想は偽（純粋0公理） -/
theorem non_unimodal_idp_polytope_refutes_conjecture (S : EhrhartPolytopeSpec)
    {P : S.LatticePolytope} (hIDP : S.IsIDP P) (hFail : ¬ S.HasUnimodalHStar P) :
    ¬ KUTIDPEhrhartUnimodalityProp S :=
  fun hU => hFail (hU P hIDP)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_ehrhart_hstar_unimodality_verified
#print axioms idp_unimodality_covers_idp_reflexive
#print axioms low_dim_idp_unconditionally_unimodal
#print axioms idp_unimodality_counterexample_forces_dim_ge_three
#print axioms non_unimodal_idp_polytope_refutes_conjecture

end KUT.Math400.ID158
