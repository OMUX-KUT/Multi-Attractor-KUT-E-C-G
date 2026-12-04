/-
  Module      : KUT.Math400.ID189.FreeGroupFactorsScope
  Version     : v2.3.0 (Cross-Domain Frontier [Operator Algebras / II₁ Factors]: ID189 Free Group Factors Isomorphism Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID189
  Slug        : free-group-factors-isomorphism-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID189

/-- 自由群フォンノイマン環 L(𝔽_n)（n ≥ 2）の同型関係と Dykema (1994) / Rădulescu (1994) 二分法定理の契約仕様 -/
structure FreeGroupFactorSpec where
  /-- L(𝔽_m) ≅ L(𝔽_n)（フォンノイマン環としての *-同型）述語 -/
  FactorIso : ℕ → ℕ → Prop
  iso_refl : ∀ n : ℕ, 2 ≤ n → FactorIso n n
  iso_symm : ∀ {m n : ℕ}, FactorIso m n → FactorIso n m
  iso_trans : ∀ {m n k : ℕ}, FactorIso m n → FactorIso n k → FactorIso m k
  /-- Dykema (1994) / Rădulescu (1994) 二分法：すべての n ≥ 2 が互いに同型か、あるいは異なる2つはすべて非同型かの厳密二択 -/
  dykema_radulescu_dichotomy :
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → FactorIso m n) ∨
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m ≠ n → ¬ FactorIso m n)

/--
  KUT-MATH-400-ID189 検証対象命題（同型分岐）：すべての自由群因子 L(𝔽_m), L(𝔽_n)（m, n ≥ 2）は互いに同型である（Prop 定義のみ）
-/
def KUTFreeGroupFactorsAllIsoProp (S : FreeGroupFactorSpec) : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → S.FactorIso m n

/-- 対立分岐（非同型分岐）：異なる任意の m ≠ n（m, n ≥ 2）に対し L(𝔽_m) ≇ L(𝔽_n) -/
def FreeGroupFactorsAllNonIsoProp (S : FreeGroupFactorSpec) : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m ≠ n → ¬ S.FactorIso m n

/-! ### 無条件・Zero-Sorry 検証定理群（L(𝔽₂)≅L(𝔽₃)からの全同型・全非同型・完全同値還元・二分法排他性・反証対偶、全5定理純粋0公理） -/

/-- Dykema–Rădulescu 帰結1：L(𝔽₂) ≅ L(𝔽₃) が成立すれば、すべての自由群因子（n ≥ 2）が互いに同型である（純粋0公理） -/
theorem iso_two_three_implies_all_iso (S : FreeGroupFactorSpec)
    (h23 : S.FactorIso 2 3) :
    KUTFreeGroupFactorsAllIsoProp S := by
  rcases S.dykema_radulescu_dichotomy with hAll | hNon
  · exact hAll
  · exact absurd h23 (hNon 2 3 (le_refl 2) (by decide) (by decide))

/-- Dykema–Rădulescu 帰結2：L(𝔽₂) ≇ L(𝔽₃) であれば、異なる任意の2つの自由群因子はすべて非同型である（純粋0公理） -/
theorem non_iso_two_three_implies_all_non_iso (S : FreeGroupFactorSpec)
    (hNo23 : ¬ S.FactorIso 2 3) :
    FreeGroupFactorsAllNonIsoProp S := by
  rcases S.dykema_radulescu_dichotomy with hAll | hNon
  · exact absurd (hAll 2 3 (le_refl 2) (by decide)) hNo23
  · exact hNon

/-- 無限族問題の単一対還元：自由群因子同型問題（全 m, n ≥ 2）は単一命題 L(𝔽₂) ≅ L(𝔽₃) と厳密に同値である（純粋0公理） -/
theorem free_group_all_iso_iff_two_three (S : FreeGroupFactorSpec) :
    KUTFreeGroupFactorsAllIsoProp S ↔ S.FactorIso 2 3 :=
  ⟨fun hAll => hAll 2 3 (le_refl 2) (by decide), iso_two_three_implies_all_iso S⟩

/-- Dykema–Rădulescu 二分法の2つの分岐（全同型 vs 全非同型）は互いに厳密に排他的である（純粋0公理） -/
theorem all_iso_and_all_non_iso_disjoint (S : FreeGroupFactorSpec)
    (hAll : KUTFreeGroupFactorsAllIsoProp S) :
    ¬ FreeGroupFactorsAllNonIsoProp S :=
  fun hNon => hNon 2 3 (le_refl 2) (by decide) (by decide) (hAll 2 3 (le_refl 2) (by decide))

/-- 反証対偶：ある1組 m, n ≥ 2 で L(𝔽_m) ≇ L(𝔽_n) が証明されれば全同型分岐は偽である（純粋0公理） -/
theorem non_iso_pair_refutes_all_iso (S : FreeGroupFactorSpec) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hNo : ¬ S.FactorIso m n) :
    ¬ KUTFreeGroupFactorsAllIsoProp S :=
  fun hAll => hNo (hAll m n hm hn)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms iso_two_three_implies_all_iso
#print axioms non_iso_two_three_implies_all_non_iso
#print axioms free_group_all_iso_iff_two_three
#print axioms all_iso_and_all_non_iso_disjoint
#print axioms non_iso_pair_refutes_all_iso

end KUT.Math400.ID189
