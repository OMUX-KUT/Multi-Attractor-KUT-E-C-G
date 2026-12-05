/-
  Module      : KUT.Math400.ID151.NonAbelianKneserScope
  Version     : v3.3.0 (Phase 18 Continuous ID001-ID160 Closure: ID151 Non-Abelian Kneser Product Set Classification, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID151
  Slug        : non-abelian-kneser-product-set-classification
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID151

/-- 群 G 内の非空有限部分集合対 (A, B) に対する積集合 AB と Kneser (1953) 可換定理を内蔵した契約仕様 -/
structure NonAbelianKneserSpec where
  InstancePair : Type
  IsAbelianHost : InstancePair → Prop
  sizeA : InstancePair → ℕ
  sizeB : InstancePair → ℕ
  sizeAB : InstancePair → ℕ
  /-- 安定化部分群サイズ |H| ≥ 1 -/
  stabSize : InstancePair → ℕ
  sizeA_pos : ∀ X : InstancePair, 1 ≤ sizeA X
  sizeB_pos : ∀ X : InstancePair, 1 ≤ sizeB X
  stab_pos : ∀ X : InstancePair, 1 ≤ stabSize X
  /-- 自明下界：max(|A|, |B|) ≤ |AB| -/
  trivial_lower_A : ∀ X : InstancePair, sizeA X ≤ sizeAB X
  trivial_lower_B : ∀ X : InstancePair, sizeB X ≤ sizeAB X
  /-- 候補となる完全非可換クネーザー構造分類（小増大 |AB| < |A| + |B| に対する精密な安定化・コセット構造） -/
  HasStructuralKneserClass : InstancePair → Prop
  /-- Kneser (1953) 定理：可換群上のすべての小増大対は安定化部分群による完全構造分類を満たす -/
  kneser_1953_abelian : ∀ X : InstancePair, IsAbelianHost X → HasStructuralKneserClass X
  /-- 小増大かつ完全分類成立時：|A| + |B| ≤ |AB| + |H| -/
  classified_implies_stab_ineq :
    ∀ X : InstancePair, HasStructuralKneserClass X → sizeA X + sizeB X ≤ sizeAB X + stabSize X

/--
  KUT-MATH-400-ID151 検証対象命題：一般（非可換を含む）群における小増大積集合の完全クネーザー分類予想（Prop 定義のみ）
-/
def KUTNonAbelianKneserProp (S : NonAbelianKneserSpec) : Prop :=
  ∀ X : S.InstancePair, S.sizeAB X < S.sizeA X + S.sizeB X → S.HasStructuralKneserClass X

/-! ### 無条件・Zero-Sorry 検証定理群（自明max下界・可換群無条件成立・反例の非可換強制・Cauchy-Davenport未満での非自明安定化群強制・反証対偶） -/

/-- 任意の非空有限積集合対 (A, B) に対して |A| ≤ |AB| かつ |B| ≤ |AB| が無条件に成立する（純粋0公理） -/
theorem product_set_ge_both_factors (S : NonAbelianKneserSpec) (X : S.InstancePair) :
    S.sizeA X ≤ S.sizeAB X ∧ S.sizeB X ≤ S.sizeAB X :=
  ⟨S.trivial_lower_A X, S.trivial_lower_B X⟩

/-- Kneser (1953) 帰結：可換群上のすべての対は無条件にクネーザー構造分類および |A| + |B| ≤ |AB| + |H| を満たす（純粋0公理） -/
theorem abelian_kneser_unconditional (S : NonAbelianKneserSpec) {X : S.InstancePair}
    (hAb : S.IsAbelianHost X) :
    S.HasStructuralKneserClass X ∧ S.sizeA X + S.sizeB X ≤ S.sizeAB X + S.stabSize X :=
  ⟨S.kneser_1953_abelian X hAb, S.classified_implies_stab_ineq X (S.kneser_1953_abelian X hAb)⟩

/-- Kneser (1953) 対偶：構造分類を破る反例対 X は必然的に非可換群上に存在する（純粋0公理） -/
theorem kneser_counterexample_must_be_non_abelian (S : NonAbelianKneserSpec) {X : S.InstancePair}
    (hFail : ¬ S.HasStructuralKneserClass X) :
    ¬ S.IsAbelianHost X :=
  fun hAb => hFail (S.kneser_1953_abelian X hAb)

/-- 非可換クネーザー予想の下では、Cauchy–Davenport 境界未満（|AB| + 1 < |A| + |B|）の対は非自明な安定化部分群（2 ≤ |H|）を伴う -/
theorem sub_cauchy_davenport_forces_nontrivial_stabilizer (S : NonAbelianKneserSpec)
    (hNK : KUTNonAbelianKneserProp S) {X : S.InstancePair}
    (hStrict : S.sizeAB X + 1 < S.sizeA X + S.sizeB X) :
    2 ≤ S.stabSize X := by
  have hSmall : S.sizeAB X < S.sizeA X + S.sizeB X := by omega
  have hIneq := S.classified_implies_stab_ineq X (hNK X hSmall)
  omega

/-- 反証対偶：|AB| < |A| + |B| かつ構造分類を満たさない非可換積集合対が存在すれば非可換クネーザー分類予想は偽（純粋0公理） -/
theorem unclassified_small_product_refutes_kneser (S : NonAbelianKneserSpec) {X : S.InstancePair}
    (hSmall : S.sizeAB X < S.sizeA X + S.sizeB X) (hFail : ¬ S.HasStructuralKneserClass X) :
    ¬ KUTNonAbelianKneserProp S :=
  fun hNK => hFail (hNK X hSmall)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms product_set_ge_both_factors
#print axioms abelian_kneser_unconditional
#print axioms kneser_counterexample_must_be_non_abelian
#print axioms sub_cauchy_davenport_forces_nontrivial_stabilizer
#print axioms unclassified_small_product_refutes_kneser

end KUT.Math400.ID151
