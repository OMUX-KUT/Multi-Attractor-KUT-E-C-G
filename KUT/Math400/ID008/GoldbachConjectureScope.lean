/-
  Module      : KUT.Math400.ID008.GoldbachConjectureScope
  Version     : v1.7.0 (Phase 2 Cluster: ID008 Goldbach's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID008
  Slug        : goldbach-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID008

/-- 強ゴールドバッハ表現：自然数 N が 2 個の素数の和 p + q で表される -/
def IsGoldbachSum (N : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N

/-- 弱（3項）ゴールドバッハ表現：自然数 N が 3 個の素数の和 p + q + r で表される -/
def IsTernaryGoldbachSum (N : ℕ) : Prop :=
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = N

/--
  KUT-MATH-400-ID008 検証対象命題：強ゴールドバッハ予想（Prop 定義のみ。公理化しない）
  4 以上のすべての偶数 2n（n ≥ 2）は 2 つの素数の和として表される。
-/
def KUTStrongGoldbachProp : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsGoldbachSum (2 * n)

/-- Helfgott (2013) の弱ゴールドバッハ命題仕様：7 以上のすべての奇数は 3 個の素数の和で表される -/
def HelfgottWeakGoldbachProp : Prop :=
  ∀ m : ℕ, 7 ≤ m → m % 2 = 1 → IsTernaryGoldbachSum m

/-- Chen (1973) の半素数表現仕様契約：十分大きい偶数は「素数 + 高々2素数の積」で表される -/
structure ChenSemiprimeSpec where
  N₀ : ℕ
  chen_repr :
    ∀ n : ℕ, N₀ ≤ n →
      ∃ p a b : ℕ, Nat.Prime p ∧ Nat.Prime a ∧ (b = 1 ∨ Nat.Prime b) ∧ 2 * n = p + a * b

/-! ### 無条件・Zero-Sorry 検証定理群（強⇒弱含意・初期基底検証・反証対偶） -/

/-- 強ゴールドバッハ予想が成立すれば、7以上の全奇数に対する弱ゴールドバッハ命題が直ちに従う -/
theorem strong_goldbach_implies_weak_goldbach (hS : KUTStrongGoldbachProp) :
    HelfgottWeakGoldbachProp := by
  intro m hm7 hm_odd
  have hn2 : 2 ≤ (m - 3) / 2 := by omega
  obtain ⟨p, q, hp, hq, hpq⟩ := hS ((m - 3) / 2) hn2
  have h3 : Nat.Prime 3 := by decide
  refine ⟨p, q, 3, hp, hq, h3, ?_⟩
  omega

/-- 最小対象偶数 4 = 2 + 2 の強ゴールドバッハ表現（カーネル計算検証） -/
theorem goldbach_base_four : IsGoldbachSum 4 :=
  ⟨2, 2, by decide, by decide, rfl⟩

/-- 初期偶数 6 = 3 + 3 および 8 = 3 + 5 の強ゴールドバッハ表現 -/
theorem goldbach_base_six_and_eight : IsGoldbachSum 6 ∧ IsGoldbachSum 8 :=
  ⟨⟨3, 3, by decide, by decide, rfl⟩, ⟨3, 5, by decide, by decide, rfl⟩⟩

/-- 定義域整合性：n ≥ 2 ならば 2n は 4 以上の偶数である -/
theorem goldbach_target_even_ge_four {n : ℕ} (hn : 2 ≤ n) :
    4 ≤ 2 * n ∧ (2 * n) % 2 = 0 := by
  omega

/-- 反証対偶：2素数和で表せない偶数 2n（n ≥ 2）が1つでも存在すれば強ゴールドバッハ予想は偽である -/
theorem counterexample_refutes_strong_goldbach {n : ℕ} (hn : 2 ≤ n)
    (hNo : ¬ IsGoldbachSum (2 * n)) :
    ¬ KUTStrongGoldbachProp := by
  intro hS
  exact hNo (hS n hn)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms strong_goldbach_implies_weak_goldbach
#print axioms goldbach_base_four
#print axioms goldbach_base_six_and_eight
#print axioms goldbach_target_even_ge_four
#print axioms counterexample_refutes_strong_goldbach

end KUT.Math400.ID008
