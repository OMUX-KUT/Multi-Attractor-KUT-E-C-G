/-
  Module      : KUT.Math400.ID018.HardyLittlewoodKTupleScope
  Version     : v1.9.0 (Phase 4 Cluster: ID018 Hardy-Littlewood k-Tuple Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID018
  Slug        : hardy-littlewood-k-tuple-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID018

/-- 有限整数組 H が許容（admissible）である定義：すべての素数 p に対し全剰余類を覆わない -/
def IsAdmissibleTuple (H : List ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, (r + h) % p ≠ 0

/-- 許容 k-組 H の同時素数生成集合 { n ∈ ℕ | ∀ h ∈ H, Nat.Prime (n + h) } -/
def PrimeTupleSet (H : List ℕ) : Set ℕ :=
  { n : ℕ | ∀ h ∈ H, Nat.Prime (n + h) }

/--
  KUT-MATH-400-ID018 検証対象命題：ハーディ・リトルウッドの第1予想（k-組素数予想、Prop 定義のみ）
-/
def KUTHardyLittlewoodFirstProp : Prop :=
  ∀ H : List ℕ, H ≠ [] → IsAdmissibleTuple H → (PrimeTupleSet H).Infinite

/-! ### 無条件・Zero-Sorry 検証定理群（(0,2)許容性・(0,2,4)非許容性・双子素数還元・(3,5,7)一意性・部分組閉性） -/

/-- 双子素数パターン [0, 2] はすべての素数 p に対して許容組である -/
theorem tuple_0_2_is_admissible : IsAdmissibleTuple [0, 2] := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  by_cases h2 : p = 2
  · subst h2
    refine ⟨1, by omega, ?_⟩
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> omega
  · by_cases h3 : p = 3
    · subst h3
      refine ⟨2, by omega, ?_⟩
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> omega
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp4 : p = 4 := by omega
        subst hp4
        have hnot : ¬ Nat.Prime 4 := by decide
        exact hnot hp
      refine ⟨1, by omega, ?_⟩
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · have : (1 + 0) % p = 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have : (1 + 2) % p = 3 := Nat.mod_eq_of_lt (by omega)
        omega

/-- 三つ子素数パターン [0, 2, 4] は p = 3 で全剰余類を覆うため非許容組である -/
theorem tuple_0_2_4_not_admissible : ¬ IsAdmissibleTuple [0, 2, 4] := by
  intro hAdm
  obtain ⟨r, hr3, hAvoid⟩ := hAdm 3 (by decide)
  have h0 := hAvoid 0 (by simp)
  have h2 := hAvoid 2 (by simp)
  have h4 := hAvoid 4 (by simp)
  omega

/-- ハーディ・リトルウッド第1予想が成立すれば、H = [0, 2] の特殊化として双子素数予想が直ちに従う -/
theorem hl1_implies_twin_prime (hHL1 : KUTHardyLittlewoodFirstProp) :
    { p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2) }.Infinite := by
  have hInf := hHL1 [0, 2] (by simp) tuple_0_2_is_admissible
  have hEq : PrimeTupleSet [0, 2] = { p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2) } := by
    ext p
    simp [PrimeTupleSet]
  rwa [hEq] at hInf

/-- 非許容組 [0, 2, 4] の素数証人は n = 3（すなわち (3, 5, 7)）ただ1つに限られる -/
theorem prime_triple_0_2_4_unique_three {n : ℕ}
    (h0 : Nat.Prime n) (h2 : Nat.Prime (n + 2)) (h4 : Nat.Prime (n + 4)) :
    n = 3 := by
  by_cases hmod0 : n % 3 = 0
  · have hdvd : 3 ∣ n := Nat.dvd_of_mod_eq_zero hmod0
    rcases h0.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega
  · by_cases hmod1 : n % 3 = 1
    · have hdvd : 3 ∣ n + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have hn2 : 2 ≤ n := h0.two_le
      rcases h2.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega
    · have hdvd : 3 ∣ n + 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have hn2 : 2 ≤ n := h0.two_le
      rcases h4.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega

/-- 許容性の単調遺伝：許容組 H の任意の部分リスト（包含組）H' も再び許容組である -/
theorem admissible_of_subset {H₁ H₂ : List ℕ} (hSub : ∀ h ∈ H₁, h ∈ H₂)
    (hAdm : IsAdmissibleTuple H₂) :
    IsAdmissibleTuple H₁ := by
  intro p hp
  obtain ⟨r, hr, hAvoid⟩ := hAdm p hp
  exact ⟨r, hr, fun h hh => hAvoid h (hSub h hh)⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms tuple_0_2_is_admissible
#print axioms tuple_0_2_4_not_admissible
#print axioms hl1_implies_twin_prime
#print axioms prime_triple_0_2_4_unique_three
#print axioms admissible_of_subset

end KUT.Math400.ID018
