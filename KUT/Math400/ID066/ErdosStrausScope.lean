/-
  Module      : KUT.Math400.ID066.ErdosStrausScope
  Version     : v2.6.0 (Phase 11 Quarter Milestone: ID066 Erdos-Straus Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID066
  Slug        : erdos-straus-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace KUT.Math400.ID066

/-- エジプト分数 4/n = 1/x + 1/y + 1/z の分母払拭形（自然数完全定式化） -/
def HasErdosStrausRep (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)

/--
  KUT-MATH-400-ID066 検証対象命題：エルデシュ・シュトラウス予想（Prop 定義のみ。公理化しない）
  すべての整数 n ≥ 2 に対して 4/n = 1/x + 1/y + 1/z を満たす正整数 (x, y, z) が存在する。
-/
def KUTErdosStrausConjectureProp : Prop :=
  ∀ n : ℕ, 2 ≤ n → HasErdosStrausRep n

/-! ### 無条件・Zero-Sorry 具体的算術検証定理群（乗法的閉性・全偶数解決・全3の倍数解決・n=5具体証人・反証対偶） -/

/-- 乗法的閉性（素数還元補題）：n が解を持てば、任意の正整数倍 m · n（m ≥ 1）も解を持つ -/
theorem erdos_straus_mul_closed {n m : ℕ} (hm : 1 ≤ m) (hRep : HasErdosStrausRep n) :
    HasErdosStrausRep (m * n) := by
  obtain ⟨x, y, z, hx, hy, hz, hEq⟩ := hRep
  refine ⟨m * x, m * y, m * z, Nat.mul_le_mul hm hx, Nat.mul_le_mul hm hy, Nat.mul_le_mul hm hz, ?_⟩
  calc
    4 * (m * x) * (m * y) * (m * z) = m * m * m * (4 * x * y * z) := by ring
    _ = m * m * m * (n * (x * y + x * z + y * z)) := by rw [hEq]
    _ = m * n * (m * x * (m * y) + m * x * (m * z) + m * y * (m * z)) := by ring

/-- 無条件解決族 1（全偶数 n = 2k, k ≥ 1）：4/(2k) = 1/k + 1/(2k) + 1/(2k) -/
theorem erdos_straus_even_unconditional {k : ℕ} (hk : 1 ≤ k) :
    HasErdosStrausRep (2 * k) := by
  refine ⟨k, 2 * k, 2 * k, hk, by omega, by omega, ?_⟩
  ring

/-- 無条件解決族 2（全 3 の倍数 n = 3k, k ≥ 1）：4/(3k) = 1/k + 1/(6k) + 1/(6k) -/
theorem erdos_straus_mult_three_unconditional {k : ℕ} (hk : 1 ≤ k) :
    HasErdosStrausRep (3 * k) := by
  refine ⟨k, 6 * k, 6 * k, hk, by omega, by omega, ?_⟩
  ring

/-- 具体素数検証（n = 5）：4/5 = 1/2 + 1/4 + 1/20（純粋0公理） -/
theorem erdos_straus_five_witness :
    HasErdosStrausRep 5 :=
  ⟨2, 4, 20, by decide, by decide, by decide, by decide⟩

/-- 反証対偶：エジプト分数分解を持たない整数 n ≥ 2（必然的に n ≡ 1 (mod 24) 型の素数）が存在すれば予想は偽（純粋0公理） -/
theorem unrepresentable_ge_two_refutes_erdos_straus {n : ℕ}
    (hn : 2 ≤ n) (hNo : ¬ HasErdosStrausRep n) :
    ¬ KUTErdosStrausConjectureProp :=
  fun hES => hNo (hES n hn)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms erdos_straus_mul_closed
#print axioms erdos_straus_even_unconditional
#print axioms erdos_straus_mult_three_unconditional
#print axioms erdos_straus_five_witness
#print axioms unrepresentable_ge_two_refutes_erdos_straus

end KUT.Math400.ID066
