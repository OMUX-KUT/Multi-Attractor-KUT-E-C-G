/-
  Module      : KUT.Math400.ID082.KaplanskyIdempotentScope
  Version     : v2.7.0 (Phase 12 Continuous Cluster: ID082 Kaplansky Idempotent Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID082
  Slug        : kaplansky-idempotent-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID082

/-- 無捩群 G と体 K 上の群環 K[G] における冪等元と零因子（ID081 零因子予想との直接橋渡し）の契約仕様 -/
structure GroupRingIdempotentSpec where
  RingElem : Type
  zero : RingElem
  one : RingElem
  mul : RingElem → RingElem → RingElem
  sub : RingElem → RingElem → RingElem
  zero_ne_one : zero ≠ one
  /-- 冪等元 e² = e の補元積等式：e · (1 - e) = 0 -/
  idemp_complement_mul_zero : ∀ e : RingElem, mul e e = e → mul e (sub one e) = zero
  /-- 1 - e = 0 ⇔ e = 1 -/
  sub_one_eq_zero_iff : ∀ e : RingElem, sub one e = zero ↔ e = one

/-- 関連問題 ID081（カプランスキー零因子予想）：K[G] に非自明零因子が存在しない -/
def NoZeroDivisorsProp (S : GroupRingIdempotentSpec) : Prop :=
  ∀ a b : S.RingElem, ¬ (a ≠ S.zero ∧ b ≠ S.zero ∧ S.mul a b = S.zero)

/--
  KUT-MATH-400-ID082 検証対象命題：カプランスキーの冪等元予想（Prop 定義のみ）
  無捩群 G の群環 K[G] における任意の冪等元 e（e² = e）は自明（e = 0 または e = 1）である。
-/
def KUTKaplanskyIdempotentProp (S : GroupRingIdempotentSpec) : Prop :=
  ∀ e : S.RingElem, S.mul e e = e → e = S.zero ∨ e = S.one

/-! ### 無条件・Zero-Sorry 検証定理群（ID081⇒ID082直接橋渡し・非自明冪等元⇒零因子対・ID081対偶・補元非零性・反証対偶） -/

/-- 古典的橋渡し（ID081 ⇒ ID082）：カプランスキー零因子予想が成立すれば、カプランスキー冪等元予想が直ちに従う -/
theorem zero_divisor_conjecture_implies_idempotent (S : GroupRingIdempotentSpec)
    (hZD : NoZeroDivisorsProp S) :
    KUTKaplanskyIdempotentProp S := by
  intro e hIdemp
  by_cases h0 : e = S.zero
  · exact Or.inl h0
  · by_cases h1 : e = S.one
    · exact Or.inr h1
    · have hSubNe : S.sub S.one e ≠ S.zero := fun hEq => h1 ((S.sub_one_eq_zero_iff e).mp hEq)
      exact absurd ⟨h0, hSubNe, S.idemp_complement_mul_zero e hIdemp⟩ (hZD e (S.sub S.one e))

/-- 具体的零因子構成：非自明冪等元 e（e ≠ 0, e ≠ 1）が存在すれば (e, 1 - e) は非自明な零因子対を形成する（純粋0公理） -/
theorem nontrivial_idempotent_yields_zero_divisor_pair (S : GroupRingIdempotentSpec) {e : S.RingElem}
    (hIdemp : S.mul e e = e) (hNe0 : e ≠ S.zero) (hNe1 : e ≠ S.one) :
    e ≠ S.zero ∧ S.sub S.one e ≠ S.zero ∧ S.mul e (S.sub S.one e) = S.zero :=
  ⟨hNe0, fun hEq => hNe1 ((S.sub_one_eq_zero_iff e).mp hEq), S.idemp_complement_mul_zero e hIdemp⟩

/-- ID081 対偶反証：群環 K[G] に非自明冪等元が存在すればカプランスキー零因子予想（ID081）も偽である（純粋0公理） -/
theorem nontrivial_idempotent_refutes_zero_divisor_conjecture (S : GroupRingIdempotentSpec) {e : S.RingElem}
    (hIdemp : S.mul e e = e) (hNe0 : e ≠ S.zero) (hNe1 : e ≠ S.one) :
    ¬ NoZeroDivisorsProp S :=
  fun hZD => hZD e (S.sub S.one e) (nontrivial_idempotent_yields_zero_divisor_pair S hIdemp hNe0 hNe1)

/-- e ≠ 1 ならば補元 1 - e は非零である（純粋0公理） -/
theorem idempotent_complement_nonzero_of_ne_one (S : GroupRingIdempotentSpec) {e : S.RingElem}
    (hNe1 : e ≠ S.one) :
    S.sub S.one e ≠ S.zero :=
  fun hEq => hNe1 ((S.sub_one_eq_zero_iff e).mp hEq)

/-- 反証対偶：e² = e かつ e ≠ 0, e ≠ 1 を満たす非自明冪等元が 1 つでも存在すれば冪等元予想は偽である（純粋0公理） -/
theorem nontrivial_idempotent_refutes_kaplansky_idempotent (S : GroupRingIdempotentSpec) {e : S.RingElem}
    (hIdemp : S.mul e e = e) (hNe0 : e ≠ S.zero) (hNe1 : e ≠ S.one) :
    ¬ KUTKaplanskyIdempotentProp S := by
  intro hKI
  rcases hKI e hIdemp with h0 | h1
  · exact hNe0 h0
  · exact hNe1 h1

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms zero_divisor_conjecture_implies_idempotent
#print axioms nontrivial_idempotent_yields_zero_divisor_pair
#print axioms nontrivial_idempotent_refutes_zero_divisor_conjecture
#print axioms idempotent_complement_nonzero_of_ne_one
#print axioms nontrivial_idempotent_refutes_kaplansky_idempotent

end KUT.Math400.ID082
