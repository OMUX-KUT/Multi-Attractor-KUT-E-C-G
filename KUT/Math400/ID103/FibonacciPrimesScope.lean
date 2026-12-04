/-
  Module      : KUT.Math400.ID103.FibonacciPrimesScope
  Version     : v2.8.0 (Phase 13 Continuous Cluster: ID103 Infinitude of Fibonacci Primes, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID103
  Slug        : infinitude-of-fibonacci-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID103

/-- 標準フィボナッチ数列 F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- フィボナッチ素数の素数性・添字素数性（n ≠ 4 の古典整除帰結）の契約仕様 -/
structure FibonacciPrimeSpec where
  IsPrimeNat : ℕ → Prop
  /-- 古典整除定理の帰結：F_n が素数ならば、例外 n = 4（F_4 = 3）を除き添字 n 自身が素数である -/
  fib_prime_index_prime_or_four : ∀ n : ℕ, IsPrimeNat (fib n) → IsPrimeNat n ∨ n = 4

/--
  KUT-MATH-400-ID103 検証対象命題：フィボナッチ素数の無限性予想（Prop 定義のみ）
  任意の自然数 N に対して、n ≥ N かつ F_n が素数となる添字 n が存在する。
-/
def KUTFibonacciPrimesInfProp (S : FibonacciPrimeSpec) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ S.IsPrimeNat (fib n)

/-! ### 無条件・Zero-Sorry 検証定理群（初期具体値検証・厳密増大証人・添字非有界性・n>4素数添字強制・反証対偶） -/

/-- 具体フィボナッチ素数初期値のカーネル検証：F₃ = 2, F₄ = 3, F₅ = 5, F₇ = 13, F₁₁ = 89（純粋0公理） -/
theorem fib_concrete_prime_values :
    fib 3 = 2 ∧ fib 4 = 3 ∧ fib 5 = 5 ∧ fib 7 = 13 ∧ fib 11 = 89 := by
  decide

/-- フィボナッチ素数無限性予想が成立すれば、任意の N を厳密に超える（N < n）フィボナッチ素数添字 n が存在する -/
theorem fib_primes_inf_implies_strictly_larger (S : FibonacciPrimeSpec)
    (hInf : KUTFibonacciPrimesInfProp S) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ S.IsPrimeNat (fib n) := by
  obtain ⟨n, hge, hP⟩ := hInf (N + 1)
  exact ⟨n, by omega, hP⟩

/-- フィボナッチ素数無限性予想の下では、フィボナッチ素数の添字集合に有限の上界 B は存在しない -/
theorem fib_primes_inf_implies_unbounded_indices (S : FibonacciPrimeSpec)
    (hInf : KUTFibonacciPrimesInfProp S) :
    ¬ ∃ B : ℕ, ∀ n : ℕ, S.IsPrimeNat (fib n) → n ≤ B := by
  intro ⟨B, hBound⟩
  obtain ⟨n, hgt, hP⟩ := fib_primes_inf_implies_strictly_larger S hInf B
  have hle := hBound n hP
  omega

/-- 添字 n > 4 で F_n が素数であれば、添字 n 自身が素数である（純粋0公理＋omega） -/
theorem fib_prime_index_gt_four_must_be_prime (S : FibonacciPrimeSpec) {n : ℕ}
    (hgt : 4 < n) (hP : S.IsPrimeNat (fib n)) :
    S.IsPrimeNat n := by
  rcases S.fib_prime_index_prime_or_four n hP with hPrime | h4
  · exact hPrime
  · omega

/-- 反証対偶：フィボナッチ素数の添字が有限上界 B 以下に尽きるなら無限性予想は偽である -/
theorem finite_upper_bound_refutes_fib_primes_inf (S : FibonacciPrimeSpec) {B : ℕ}
    (hBound : ∀ n : ℕ, S.IsPrimeNat (fib n) → n ≤ B) :
    ¬ KUTFibonacciPrimesInfProp S :=
  fun hInf => fib_primes_inf_implies_unbounded_indices S hInf ⟨B, hBound⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms fib_concrete_prime_values
#print axioms fib_primes_inf_implies_strictly_larger
#print axioms fib_primes_inf_implies_unbounded_indices
#print axioms fib_prime_index_gt_four_must_be_prime
#print axioms finite_upper_bound_refutes_fib_primes_inf

end KUT.Math400.ID103
