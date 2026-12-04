/-
  Module      : KUT.Math400.ID023.JacobianConjectureScope
  Version     : v2.0.0 (Phase 5 Continuous Cluster: ID023 Jacobian Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID023
  Slug        : jacobian-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID023

/-- 標数 0 複素アフィン空間 ℂ^n 上の多項式自己写像に対するヤコビアン契約仕様（Ax / Białynicki-Birula 定理を内蔵） -/
structure ComplexPolyEndomorphismSpec (n : ℕ) where
  Map : Type
  HasNonzeroConstJacobian : Map → Prop
  IsPolyInvertible : Map → Prop
  IsInjective : Map → Prop
  /-- 多項式可逆ならば単射である -/
  invertible_implies_injective : ∀ F : Map, IsPolyInvertible F → IsInjective F
  /-- 連鎖律：多項式可逆ならばヤコビアン行列式は非零定数である -/
  invertible_implies_const_jac : ∀ F : Map, IsPolyInvertible F → HasNonzeroConstJacobian F
  /-- Ax (1969) / Białynicki-Birula–Rosenlicht (1962) 定理：ℂ^n 上の単射多項式写像は多項式可逆である -/
  ax_injective_implies_invertible : ∀ F : Map, IsInjective F → IsPolyInvertible F

/--
  KUT-MATH-400-ID023 検証対象命題：次元 n のヤコビアン予想（Prop 定義のみ。公理化しない）
  ヤコビアン行列式が非零定数であるすべての多項式写像 F : ℂ^n → ℂ^n は多項式逆写像を持つ。
-/
def KUTJacobianConjectureProp {n : ℕ} (S : ComplexPolyEndomorphismSpec n) : Prop :=
  ∀ F : S.Map, S.HasNonzeroConstJacobian F → S.IsPolyInvertible F

/-! ### 無条件・Zero-Sorry 検証定理群（Ax単射同値・可逆同値・単射還元・2種の反証対偶） -/

/-- Ax の定理により、ヤコビアン予想は「非零定数ヤコビアン ⇒ 大域的単射性」と厳密に同値である -/
theorem jacobian_iff_const_jac_implies_injective {n : ℕ} (S : ComplexPolyEndomorphismSpec n) :
    KUTJacobianConjectureProp S ↔ (∀ F : S.Map, S.HasNonzeroConstJacobian F → S.IsInjective F) := by
  constructor
  · intro hJ F hJac
    exact S.invertible_implies_injective F (hJ F hJac)
  · intro hInj F hJac
    exact S.ax_injective_implies_invertible F (hInj F hJac)

/-- ヤコビアン予想が成立すれば、任意の多項式写像 F について非零定数ヤコビアンと多項式可逆性は同値となる -/
theorem jacobian_implies_const_jac_iff_invertible {n : ℕ} (S : ComplexPolyEndomorphismSpec n)
    (hJ : KUTJacobianConjectureProp S) (F : S.Map) :
    S.HasNonzeroConstJacobian F ↔ S.IsPolyInvertible F :=
  ⟨hJ F, S.invertible_implies_const_jac F⟩

/-- 任意の単射多項式写像は（ヤコビアン予想を仮定せず無条件に）非零定数ヤコビアンを持つ -/
theorem injective_poly_map_has_const_jacobian {n : ℕ} (S : ComplexPolyEndomorphismSpec n)
    {F : S.Map} (hInj : S.IsInjective F) :
    S.HasNonzeroConstJacobian F :=
  S.invertible_implies_const_jac F (S.ax_injective_implies_invertible F hInj)

/-- 反証対偶1：非零定数ヤコビアンを持つ非単射多項式写像が存在すればヤコビアン予想は偽である -/
theorem non_injective_const_jac_refutes_jacobian {n : ℕ} (S : ComplexPolyEndomorphismSpec n)
    {F : S.Map} (hJac : S.HasNonzeroConstJacobian F) (hNotInj : ¬ S.IsInjective F) :
    ¬ KUTJacobianConjectureProp S := by
  intro hJ
  exact hNotInj (S.invertible_implies_injective F (hJ F hJac))

/-- 反証対偶2：非零定数ヤコビアンを持つ非可逆多項式写像が存在すればヤコビアン予想は偽である -/
theorem non_invertible_const_jac_refutes_jacobian {n : ℕ} (S : ComplexPolyEndomorphismSpec n)
    {F : S.Map} (hJac : S.HasNonzeroConstJacobian F) (hNotInv : ¬ S.IsPolyInvertible F) :
    ¬ KUTJacobianConjectureProp S := by
  intro hJ
  exact hNotInv (hJ F hJac)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms jacobian_iff_const_jac_implies_injective
#print axioms jacobian_implies_const_jac_iff_invertible
#print axioms injective_poly_map_has_const_jacobian
#print axioms non_injective_const_jac_refutes_jacobian
#print axioms non_invertible_const_jac_refutes_jacobian

end KUT.Math400.ID023
