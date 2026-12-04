/-
  Module      : KUT.Math400.ID052.LittlewoodDiophantineScope
  Version     : v2.4.0 (Phase 9 Continuous Cluster: ID052 Littlewood Conjecture in Diophantine Approximation, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID052
  Slug        : littlewood-conjecture-in-diophantine-approximation
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID052

/-- 実数対 (α, β) ∈ ℝ² に対する乗法的ディオファントス近似量 n · ‖nα‖ · ‖nβ‖ の契約仕様 -/
structure LittlewoodApproxSpec where
  RealPair : Type
  /-- 正整数 n ≥ 1 に対する乗法的近似積 prodDist (α, β) n = n · ‖nα‖ · ‖nβ‖ ≥ 0 -/
  prodDist : RealPair → ℕ → ℝ
  prodDist_nonneg : ∀ (p : RealPair) (n : ℕ), 1 ≤ n → 0 ≤ prodDist p n
  /-- 両成分とも悪近似可能（badly approximable）な実数対の述語 -/
  IsBadlyApproxPair : RealPair → Prop

/-- 個別の実数対 p に対するリトルウッド極限条件：lim inf_{n→∞} n · ‖nα‖ · ‖nβ‖ = 0（ε-証人版） -/
def SatisfiesLittlewoodFor (S : LittlewoodApproxSpec) (p : S.RealPair) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ S.prodDist p n < ε

/--
  KUT-MATH-400-ID052 検証対象命題：ディオファントス近似におけるリトルウッド予想（Prop 定義のみ）
  すべての実数対 (α, β) ∈ ℝ² に対して lim inf_{n→∞} n · ‖nα‖ · ‖nβ‖ = 0 が成立する。
-/
def KUTLittlewoodConjectureProp (S : LittlewoodApproxSpec) : Prop :=
  ∀ p : S.RealPair, SatisfiesLittlewoodFor S p

/-! ### 無条件・Zero-Sorry 検証定理群（有理零点証人・半幅評価十分性・半幅証人・悪近似対適用・反証対偶） -/

/-- ある正整数 n ≥ 1 で乗法的近似積が 0（例：いずれかが有理数）ならば、その実数対はリトルウッド条件を無条件に満たす -/
theorem zero_witness_satisfies_littlewood (S : LittlewoodApproxSpec) {p : S.RealPair} {n : ℕ}
    (hn : 1 ≤ n) (hZero : S.prodDist p n = 0) :
    SatisfiesLittlewoodFor S p := by
  intro ε hε
  refine ⟨n, hn, ?_⟩
  rw [hZero]
  exact hε

/-- 任意の ε > 0 に対して ε / 2 以下の近似積を与える n ≥ 1 が存在すればリトルウッド条件が成立する -/
theorem half_epsilon_bound_implies_littlewood (S : LittlewoodApproxSpec) {p : S.RealPair}
    (hHalf : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ S.prodDist p n ≤ ε / 2) :
    SatisfiesLittlewoodFor S p := by
  intro ε hε
  obtain ⟨n, hn, hle⟩ := hHalf ε hε
  exact ⟨n, hn, by linarith⟩

/-- リトルウッド予想が成立すれば、任意の実数対 p と ε > 0 に対し prodDist p n < ε / 2 の証人 n ≥ 1 が存在する -/
theorem littlewood_implies_half_epsilon_witness (S : LittlewoodApproxSpec)
    (hL : KUTLittlewoodConjectureProp S) (p : S.RealPair) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ S.prodDist p n < ε / 2 :=
  hL p (ε / 2) (by linarith)

/-- リトルウッド予想の下では、両成分が個別に悪近似可能な実数対に対しても乗法的極限は 0 となる（純粋0公理） -/
theorem littlewood_applies_to_badly_approx_pairs (S : LittlewoodApproxSpec)
    (hL : KUTLittlewoodConjectureProp S) {p : S.RealPair} (_hBad : S.IsBadlyApproxPair p) :
    SatisfiesLittlewoodFor S p :=
  hL p

/-- 反証対偶：ある実数対 p と定数 c > 0 に対し全 n ≥ 1 で c ≤ prodDist p n が成り立てばリトルウッド予想は偽 -/
theorem uniform_positive_lower_bound_refutes_littlewood (S : LittlewoodApproxSpec)
    {p : S.RealPair} {c : ℝ} (hc : 0 < c)
    (hLo : ∀ n : ℕ, 1 ≤ n → c ≤ S.prodDist p n) :
    ¬ KUTLittlewoodConjectureProp S := by
  intro hL
  obtain ⟨n, hn, hlt⟩ := hL p c hc
  have hge := hLo n hn
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms zero_witness_satisfies_littlewood
#print axioms half_epsilon_bound_implies_littlewood
#print axioms littlewood_implies_half_epsilon_witness
#print axioms littlewood_applies_to_badly_approx_pairs
#print axioms uniform_positive_lower_bound_refutes_littlewood

end KUT.Math400.ID052
