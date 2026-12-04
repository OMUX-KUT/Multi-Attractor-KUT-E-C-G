/-
  Module      : KUT.Math400.ID068.GrimmConjectureScope
  Version     : v2.6.0 (Phase 11 Quarter Milestone: ID068 Grimm's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID068
  Slug        : grimm-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID068

/-- 連続合成数ブロック n + 1, …, n + k への相異なる素因数の単射割当て契約仕様 -/
structure GrimmArithmeticSpec where
  IsPrimeNat : ℕ → Prop
  IsComposite : ℕ → Prop
  /-- 任意の合成数は少なくとも 1 つの素因数を持つ -/
  composite_has_prime_factor : ∀ m : ℕ, IsComposite m → ∃ p : ℕ, IsPrimeNat p ∧ p ∣ m

/-- ブロック [n + 1, n + k] 上のグリム素因数単射割当て存在述語 -/
def HasGrimmAssignment (S : GrimmArithmeticSpec) (n k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ i : ℕ, i < k → S.IsPrimeNat (f i) ∧ f i ∣ (n + 1 + i)) ∧
    (∀ i j : ℕ, i < k → j < k → f i = f j → i = j)

/--
  KUT-MATH-400-ID068 検証対象命題：グリムの予想（1969年、Prop 定義のみ）
  連続する k 個の合成数 n + 1, …, n + k には、互いに異なる素因数 p₁, …, p_k（p_i ∣ n + i）を割り当てられる。
-/
def KUTGrimmConjectureProp (S : GrimmArithmeticSpec) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → (∀ i : ℕ, i < k → S.IsComposite (n + 1 + i)) → HasGrimmAssignment S n k

/-! ### 無条件・Zero-Sorry 検証定理群（長さ1無条件成立・前方縮小閉性・右シフト閉性・長さ2異素数導出・反証対偶） -/

/-- 長さ k = 1 の単独合成数 n + 1 に対してはグリム割当てが無条件に成立する -/
theorem grimm_unconditional_k_one (S : GrimmArithmeticSpec) {n : ℕ}
    (hComp : S.IsComposite (n + 1)) :
    HasGrimmAssignment S n 1 := by
  obtain ⟨p, hp, hDiv⟩ := S.composite_has_prime_factor (n + 1) hComp
  refine ⟨fun _ => p, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨hp, hDiv⟩
  · intro i j hi hj _
    omega

/-- 前方縮小閉性：長さ k のグリム割当てが存在すれば、任意の k' ≤ k に対する前方部分ブロックも割当てを持つ（純粋0公理） -/
theorem grimm_assignment_restricts_prefix (S : GrimmArithmeticSpec) {n k k' : ℕ}
    (hle : k' ≤ k) (hG : HasGrimmAssignment S n k) :
    HasGrimmAssignment S n k' := by
  obtain ⟨f, hDiv, hInj⟩ := hG
  exact ⟨f, fun i hi => hDiv i (Nat.lt_of_lt_of_le hi hle),
            fun i j hi hj hEq => hInj i j (Nat.lt_of_lt_of_le hi hle) (Nat.lt_of_lt_of_le hj hle) hEq⟩

/-- 右シフト閉性：[n + 1, n + k + 1] のグリム割当ては [n + 2, n + k + 1] の割当てを導く -/
theorem grimm_assignment_shifts_right (S : GrimmArithmeticSpec) {n k : ℕ}
    (hG : HasGrimmAssignment S n (k + 1)) :
    HasGrimmAssignment S (n + 1) k := by
  obtain ⟨f, hDiv, hInj⟩ := hG
  refine ⟨fun i => f (i + 1), ?_, ?_⟩
  · intro i hi
    have h := hDiv (i + 1) (by omega)
    have hEq : n + 1 + (i + 1) = n + 1 + 1 + i := by omega
    rw [hEq] at h
    exact h
  · intro i j hi hj hEq
    have h := hInj (i + 1) (j + 1) (by omega) (by omega) hEq
    omega

/-- グリム予想の下で、連続する 2 個の合成数 n + 1, n + 2 には互いに異なる素因数 p ≠ q が存在する -/
theorem grimm_gives_two_distinct_primes_for_pair (S : GrimmArithmeticSpec)
    (hGrimm : KUTGrimmConjectureProp S) {n : ℕ}
    (h1 : S.IsComposite (n + 1)) (h2 : S.IsComposite (n + 2)) :
    ∃ p q : ℕ, S.IsPrimeNat p ∧ S.IsPrimeNat q ∧ p ∣ (n + 1) ∧ q ∣ (n + 2) ∧ p ≠ q := by
  have hBlock : ∀ i : ℕ, i < 2 → S.IsComposite (n + 1 + i) := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · exact h1
    · exact h2
  obtain ⟨f, hDiv, hInj⟩ := hGrimm n 2 (by decide) hBlock
  have h0 := hDiv 0 (by decide)
  have h1' := hDiv 1 (by decide)
  refine ⟨f 0, f 1, h0.1, h1'.1, h0.2, h1'.2, ?_⟩
  intro hEq
  have h01 := hInj 0 1 (by decide) (by decide) hEq
  omega

/-- 反証対偶：相異なる素因数割当てが不可能な連続合成数ブロック [n + 1, n + k] が存在すればグリム予想は偽（純粋0公理） -/
theorem unassignable_composite_block_refutes_grimm (S : GrimmArithmeticSpec) {n k : ℕ}
    (hk : 1 ≤ k) (hComp : ∀ i : ℕ, i < k → S.IsComposite (n + 1 + i))
    (hNo : ¬ HasGrimmAssignment S n k) :
    ¬ KUTGrimmConjectureProp S :=
  fun hGrimm => hNo (hGrimm n k hk hComp)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms grimm_unconditional_k_one
#print axioms grimm_assignment_restricts_prefix
#print axioms grimm_assignment_shifts_right
#print axioms grimm_gives_two_distinct_primes_for_pair
#print axioms unassignable_composite_block_refutes_grimm

end KUT.Math400.ID068
