/-
  Module      : KUT.Math400.ID011.CollatzConjectureScope
  Version     : v1.7.1 (Phase 2 Cluster: ID011 Collatz Conjecture, Semigroup Chunked Certificate)
  Archive ID  : KUT-MATH-400-ID011
  Slug        : collatz-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID011

/-- コラッツ1ステップ写像：偶数なら n/2、奇数なら 3n+1 -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- コラッツ k 回反復写像 T^k(n) -/
def collatzIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

@[simp] theorem collatzIter_zero (n : ℕ) : collatzIter 0 n = n := rfl

@[simp] theorem collatzIter_succ (k n : ℕ) :
    collatzIter (k + 1) n = collatzIter k (collatzStep n) := rfl

/-- コラッツ力学系の半群則：T^(a+b)(n) = T^b(T^a(n)) -/
theorem collatzIter_add (a b n : ℕ) :
    collatzIter (a + b) n = collatzIter b (collatzIter a n) := by
  induction a generalizing n with
  | zero =>
    have hz : 0 + b = b := by omega
    rw [hz, collatzIter_zero]
  | succ a ih =>
    have hs : a + 1 + b = (a + b) + 1 := by omega
    rw [hs, collatzIter_succ, collatzIter_succ]
    exact ih (collatzStep n)

/-- 正整数 n のコラッツ軌道が有限ステップで 1 に到達する述語 -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, collatzIter k n = 1

/--
  KUT-MATH-400-ID011 検証対象命題：コラッツ予想（Prop 定義のみ。公理化しない）
  すべての正整数 n ≥ 1 に対して T^k(n) = 1 となる非負整数 k が存在する。
-/
def KUTCollatzConjectureProp : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesOne n

/-- Tao (2022) 型「対数密度の意味でほとんどすべての軌道がほぼ有界」仕様契約 -/
structure TaoAlmostAllBoundedSpec where
  minOrbitVal : ℕ → ℕ
  min_val_le_self : ∀ n : ℕ, minOrbitVal n ≤ n

/-! ### 無条件・Zero-Sorry 検証定理群（自明周期・2べき無限族・奇偶構造・n=27長軌道・反証対偶） -/

/-- 自明周期 1 → 4 → 2 → 1 の完全検証 -/
theorem collatz_trivial_cycle_1_4_2_1 :
    collatzStep 1 = 4 ∧ collatzStep 4 = 2 ∧ collatzStep 2 = 1 ∧ collatzIter 3 1 = 1 := by
  decide

/-- 無限族定理：すべての 2 のべき乗 2^k はちょうど k ステップで 1 に到達する -/
theorem collatz_pow_two_reaches_one (k : ℕ) :
    collatzIter k (2 ^ k) = 1 ∧ ReachesOne (2 ^ k) := by
  have hstep : ∀ m : ℕ, collatzStep (2 * m) = m := by
    intro m
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp [collatzStep, hmod, hdiv]
  have hIter : collatzIter k (2 ^ k) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [collatzIter_succ, hpow, hstep]
      exact ih
  exact ⟨hIter, ⟨k, hIter⟩⟩

/-- 任意の奇数 n に対するコラッツ1ステップ後の値 3n+1 は必ず偶数となる -/
theorem collatz_odd_step_is_even {n : ℕ} (hodd : n % 2 = 1) :
    (collatzStep n) % 2 = 0 := by
  have hne : ¬ (n % 2 = 0) := by omega
  have hev : (3 * n + 1) % 2 = 0 := by omega
  simp [collatzStep, hne, hev]

/-- 著名な長軌道ベンチマーク n = 27（最高値 9232・111ステップで 1 到達）の半群分割カーネル証明 -/
theorem collatz_27_reaches_one_in_111_steps :
    collatzIter 111 27 = 1 ∧ ReachesOne 27 := by
  have hop : ∀ (k d r x y : ℕ), d + r = k → collatzIter d x = y →
      collatzIter k x = collatzIter r y := by
    intro k d r x y hk hxy
    rw [← hk, collatzIter_add d r x, hxy]
  have h111 : collatzIter 111 27 = 1 := by
    calc collatzIter 111 27
      _ = collatzIter 105 94   := hop 111 6 105 27   94   rfl (by decide)
      _ = collatzIter 99  322  := hop 105 6 99  94   322  rfl (by decide)
      _ = collatzIter 93  182  := hop 99  6 93  322  182  rfl (by decide)
      _ = collatzIter 87  103  := hop 93  6 87  182  103  rfl (by decide)
      _ = collatzIter 81  350  := hop 87  6 81  103  350  rfl (by decide)
      _ = collatzIter 75  1186 := hop 81  6 75  350  1186 rfl (by decide)
      _ = collatzIter 69  668  := hop 75  6 69  1186 668  rfl (by decide)
      _ = collatzIter 63  377  := hop 69  6 63  668  377  rfl (by decide)
      _ = collatzIter 57  1276 := hop 63  6 57  377  1276 rfl (by decide)
      _ = collatzIter 51  719  := hop 57  6 51  1276 719  rfl (by decide)
      _ = collatzIter 45  2429 := hop 51  6 45  719  2429 rfl (by decide)
      _ = collatzIter 39  1367 := hop 45  6 39  2429 1367 rfl (by decide)
      _ = collatzIter 33  4616 := hop 39  6 33  1367 4616 rfl (by decide)
      _ = collatzIter 27  433  := hop 33  6 27  4616 433  rfl (by decide)
      _ = collatzIter 21  244  := hop 27  6 21  433  244  rfl (by decide)
      _ = collatzIter 15  23   := hop 21  6 15  244  23   rfl (by decide)
      _ = collatzIter 9   80   := hop 15  6 9   23   80   rfl (by decide)
      _ = collatzIter 3   8    := hop 9   6 3   80   8    rfl (by decide)
      _ = 1                    := by decide
  exact ⟨h111, ⟨111, h111⟩⟩

/-- 反証対偶：1 に到達しない軌道（発散軌道または非自明周期軌道）が1つでも存在すればコラッツ予想は偽 -/
theorem non_reaching_orbit_refutes_collatz {n : ℕ} (hn : 1 ≤ n)
    (hInf : ∀ k : ℕ, collatzIter k n ≠ 1) :
    ¬ KUTCollatzConjectureProp := by
  intro hC
  obtain ⟨k, hk⟩ := hC n hn
  exact hInf k hk

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms collatz_trivial_cycle_1_4_2_1
#print axioms collatz_pow_two_reaches_one
#print axioms collatz_odd_step_is_even
#print axioms collatz_27_reaches_one_in_111_steps
#print axioms non_reaching_orbit_refutes_collatz

end KUT.Math400.ID011
