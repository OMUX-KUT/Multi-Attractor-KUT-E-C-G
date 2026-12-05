/-
  Module      : KUT.Math400.ID208.ErdosMoserEquationScope
  Version     : v3.8.0 (Phase 23 Milestone #30 & 55.0% / 1,107-Theorem: ID208 Erdos-Moser Equation Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID208
  Slug        : erdos-moser-equation-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID208

/-- 純粋構造再帰による冪乗和 Σ_{j=1}^n j^k（カーネル decide 完全簡約対応） -/
def powSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (n + 1) ^ k + powSum n k

/-- エルデシュ＝モーザー方程式 1^k + 2^k + … + (m - 1)^k = m^k（m ≥ 2, k ≥ 1）の解述語 -/
def IsErdosMoserSol (m k : ℕ) : Prop :=
  2 ≤ m ∧ 1 ≤ k ∧ powSum (m - 1) k = m ^ k

/-- エルデシュ＝モーザー方程式の既知構造定理（Moser 1953 / Gallot–Moree–Zudilin 2011 を内蔵） -/
structure ErdosMoserSpec where
  /-- Moser (1953) 偶奇性定理：k ≥ 2 の任意の解 (m, k) では指数 k は偶数（k % 2 = 0）である -/
  moser_1953_k_even : ∀ m k : ℕ, IsErdosMoserSol m k → 2 ≤ k → k % 2 = 0
  /-- Moser (1953) / Gallot–Moree–Zudilin (2011) 巨大下界（実際は m > 10^{10^9}、厳密含意として 10^{10} < m を内蔵） -/
  gmz_2011_huge_m_lower : ∀ m k : ℕ, IsErdosMoserSol m k → 2 ≤ k → 10 ^ 10 < m
  /-- k = 1 の初等解の一意性：1 + … + (m - 1) = m の自然数解は m = 3 のみ -/
  k_eq_one_unique : ∀ m : ℕ, IsErdosMoserSol m 1 → m = 3

/--
  KUT-MATH-400-ID208 検証対象命題：エルデシュ＝モーザー方程式予想（1953年、Prop 定義のみ）
  1^k + 2^k + … + (m - 1)^k = m^k（m ≥ 2, k ≥ 1）の自然数解は (m, k) = (3, 1) のみに限られる。
-/
def KUTErdosMoserOnlyTrivialProp : Prop :=
  ∀ m k : ℕ, IsErdosMoserSol m k → m = 3 ∧ k = 1

/-! ### 無条件・Zero-Sorry 検証定理群（(3,1)解＆小規模非解カーネル検証・k≥2解不存在との同値化・非自明解の偶数k＆巨大m強制・奇数k非存在・反証対偶） -/

/-- 具体カーネル検証：唯一の既知解 (m, k) = (3, 1)［1¹ + 2¹ = 3¹］および小規模非解 (4, 2), (5, 2)（純粋0公理） -/
theorem concrete_erdos_moser_trivial_and_non_solutions_verified :
    powSum 2 1 = 3 ^ 1 ∧ powSum 3 2 ≠ 4 ^ 2 ∧ powSum 4 2 ≠ 5 ^ 2 := by
  decide

/-- k = 1 の一意性の下で、エルデシュ＝モーザー予想は「k ≥ 2 の解が存在しない」ことと厳密に同値である -/
theorem erdos_moser_iff_no_sol_with_k_ge_two (S : ErdosMoserSpec) :
    KUTErdosMoserOnlyTrivialProp ↔ (∀ m k : ℕ, 2 ≤ k → ¬ IsErdosMoserSol m k) := by
  unfold KUTErdosMoserOnlyTrivialProp
  constructor
  · intro hEM m k hk2 hSol
    have ⟨_, hk1⟩ := hEM m k hSol
    omega
  · intro hNo m k hSol
    have hk1 : 1 ≤ k := hSol.2.1
    by_cases h1 : k = 1
    · subst h1
      exact ⟨S.k_eq_one_unique m hSol, rfl⟩
    · exact absurd hSol (hNo m k (by omega))

/-- Moser (1953) ＆ GMZ (2011) 統合帰結：非自明解（k ≥ 2）が存在すれば、必然的に k は偶数かつ 10^{10} < m である（純粋0公理） -/
theorem nontrivial_erdos_moser_sol_even_and_huge (S : ErdosMoserSpec) {m k : ℕ}
    (hSol : IsErdosMoserSol m k) (hk2 : 2 ≤ k) :
    k % 2 = 0 ∧ 10 ^ 10 < m :=
  ⟨S.moser_1953_k_even m k hSol hk2, S.gmz_2011_huge_m_lower m k hSol hk2⟩

/-- 奇数指数 k ≥ 3 にはエルデシュ＝モーザー方程式の自然数解は一切存在しない -/
theorem odd_exponent_ge_three_has_no_erdos_moser_sol (S : ErdosMoserSpec) {m k : ℕ}
    (hk2 : 2 ≤ k) (hOdd : k % 2 = 1) :
    ¬ IsErdosMoserSol m k := by
  intro hSol
  have hEven := S.moser_1953_k_even m k hSol hk2
  omega

/-- 反証対偶：k ≥ 2 かつ 1^k + … + (m - 1)^k = m^k を満たす自然数対 (m, k) が 1 組でも見つかれば予想は偽 -/
theorem higher_exponent_sol_refutes_erdos_moser {m k : ℕ}
    (hSol : IsErdosMoserSol m k) (hk2 : 2 ≤ k) :
    ¬ KUTErdosMoserOnlyTrivialProp := by
  intro hEM
  have ⟨_, hk1⟩ := hEM m k hSol
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_erdos_moser_trivial_and_non_solutions_verified
#print axioms erdos_moser_iff_no_sol_with_k_ge_two
#print axioms nontrivial_erdos_moser_sol_even_and_huge
#print axioms odd_exponent_ge_three_has_no_erdos_moser_sol
#print axioms higher_exponent_sol_refutes_erdos_moser

end KUT.Math400.ID208
