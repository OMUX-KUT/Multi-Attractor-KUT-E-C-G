/-
  Module      : KUT.Math400.ID081.KaplanskyZeroDivisorScope
  Version     : v2.0.0 (Cross-Domain Cluster [Algebra & Group Rings]: ID081 Kaplansky Zero-Divisor Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID081
  Slug        : kaplansky-zero-divisor-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID081

/-- 捩れのない群 G 上の群環 K[G] の乗法・冪等元補元契約仕様 -/
structure TorsionFreeGroupRingSpec where
  Elem : Type
  zero : Elem
  one : Elem
  mul : Elem → Elem → Elem
  sub : Elem → Elem → Elem
  zero_ne_one : zero ≠ one
  mul_zero : ∀ x : Elem, mul x zero = zero
  zero_mul : ∀ x : Elem, mul zero x = zero
  mul_one : ∀ x : Elem, mul x one = x
  one_mul : ∀ x : Elem, mul one x = x
  /-- 冪等元 e^2 = e に対する直交補元恒等式：e · (1 - e) = 0 -/
  idempotent_ortho : ∀ e : Elem, mul e e = e → mul e (sub one e) = zero
  /-- 1 - e = 0 ↔ e = 1 -/
  one_sub_eq_zero_iff : ∀ e : Elem, sub one e = zero ↔ e = one

/--
  KUT-MATH-400-ID081 検証対象命題：カプランスキーの零因子予想（Prop 定義のみ。公理化しない）
  捩れのない群 G と体 K に対し、群環 K[G] は非自明な零因子を持たない。
-/
def KUTKaplanskyZeroDivisorProp (R : TorsionFreeGroupRingSpec) : Prop :=
  ∀ a b : R.Elem, R.mul a b = R.zero → a = R.zero ∨ b = R.zero

/-- 関連問題 No. 82 カプランスキーの冪等元予想の命題仕様：K[G] の冪等元は 0 と 1 のみ -/
def KaplanskyIdempotentProp (R : TorsionFreeGroupRingSpec) : Prop :=
  ∀ e : R.Elem, R.mul e e = e → e = R.zero ∨ e = R.one

/-! ### 無条件・Zero-Sorry 検証定理群（自明冪等元・零因子⇒冪等元含意[ID081→ID082]・非零積保存・2種の反証対偶） -/

/-- 0 と 1 は常に群環 K[G] の自明な冪等元である -/
theorem trivial_idempotents_zero_and_one (R : TorsionFreeGroupRingSpec) :
    R.mul R.zero R.zero = R.zero ∧ R.mul R.one R.one = R.one :=
  ⟨R.zero_mul R.zero, R.one_mul R.one⟩

/-- 古典的含意定理（ID081 ⇒ ID082）：カプランスキーの零因子予想が成立すれば冪等元予想が直ちに従う -/
theorem zero_divisor_conjecture_implies_idempotent_conjecture (R : TorsionFreeGroupRingSpec)
    (hZD : KUTKaplanskyZeroDivisorProp R) :
    KaplanskyIdempotentProp R := by
  intro e he
  have hortho : R.mul e (R.sub R.one e) = R.zero := R.idempotent_ortho e he
  rcases hZD e (R.sub R.one e) hortho with h0 | h1sub
  · exact Or.inl h0
  · exact Or.inr ((R.one_sub_eq_zero_iff e).mp h1sub)

/-- 零因子予想の下では、任意の非零元2つの積は必ず非零である -/
theorem zero_divisor_conjecture_preserves_nonzero_product (R : TorsionFreeGroupRingSpec)
    (hZD : KUTKaplanskyZeroDivisorProp R) {a b : R.Elem}
    (ha : a ≠ R.zero) (hb : b ≠ R.zero) :
    R.mul a b ≠ R.zero := by
  intro hmul
  rcases hZD a b hmul with h0 | h0
  · exact ha h0
  · exact hb h0

/-- 反証対偶1（対偶含意）：非自明な冪等元 e ∉ {0, 1} が存在すれば零因子予想は偽である -/
theorem nontrivial_idempotent_refutes_zero_divisor (R : TorsionFreeGroupRingSpec)
    {e : R.Elem} (he : R.mul e e = e) (hne0 : e ≠ R.zero) (hne1 : e ≠ R.one) :
    ¬ KUTKaplanskyZeroDivisorProp R := by
  intro hZD
  rcases zero_divisor_conjecture_implies_idempotent_conjecture R hZD e he with h0 | h1
  · exact hne0 h0
  · exact hne1 h1

/-- 反証対偶2：積が 0 となる非零元対 (a, b) が1組でも存在すれば零因子予想は偽である -/
theorem nonzero_zero_divisor_pair_refutes_kaplansky (R : TorsionFreeGroupRingSpec)
    {a b : R.Elem} (ha : a ≠ R.zero) (hb : b ≠ R.zero) (hmul : R.mul a b = R.zero) :
    ¬ KUTKaplanskyZeroDivisorProp R := by
  intro hZD
  exact zero_divisor_conjecture_preserves_nonzero_product R hZD ha hb hmul

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms trivial_idempotents_zero_and_one
#print axioms zero_divisor_conjecture_implies_idempotent_conjecture
#print axioms zero_divisor_conjecture_preserves_nonzero_product
#print axioms nontrivial_idempotent_refutes_zero_divisor
#print axioms nonzero_zero_divisor_pair_refutes_kaplansky

end KUT.Math400.ID081
