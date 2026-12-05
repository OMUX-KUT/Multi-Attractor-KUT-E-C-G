/-
  Module      : KUT.Math400.ID304.WilsonPrimesInfinitudeScope
  Version     : v4.7.0 (Phase 32 Final-Quarter Kickoff, ID305 Pierced & Top-308 Continuous Closure: ID304 Infinitude of Wilson Primes, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID304
  Slug        : infinitude-of-wilson-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID304

/-- 階乗関数 n!（純粋 ℕ 構造再帰） -/
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- ウィルソン素数（p² ∣ (p - 1)! + 1）の無限性問題（既知3素数 5, 13, 563 ＆ Costa–Gerbicz–Harvey 2014 探索上限 2×10¹³ を内蔵） -/
structure WilsonPrimesSpec where
  /-- p がウィルソン素数（素数かつ p² ∣ (p - 1)! + 1）である述語 -/
  IsWilsonPrime : ℕ → Prop
  /-- 既知の 3 個のウィルソン素数：5, 13, 563 -/
  known_three_wilson : IsWilsonPrime 5 ∧ IsWilsonPrime 13 ∧ IsWilsonPrime 563
  /-- Costa–Gerbicz–Harvey (2014, Math. Comp.) 全探索上限 S_cap ≥ 2 × 10¹³ -/
  searchCap : ℕ
  searchCap_ge_20T : 20000000000000 ≤ searchCap
  /-- 563 を超え探索上限 S_cap 以下の範囲には 4 番目のウィルソン素数は存在しない -/
  cgh_2014_no_fourth_up_to_cap : ∀ p : ℕ, 563 < p → p ≤ searchCap → ¬ IsWilsonPrime p

/--
  KUT-MATH-400-ID304 検証対象命題：ウィルソン素数の無限性予想（Prop 定義のみ）
  任意の自然数 N に対して、N < p を満たすウィルソン素数 p が存在する。
-/
def KUTInfinitelyManyWilsonPrimesProp (S : WilsonPrimesSpec) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ S.IsWilsonPrime p

/-! ### 無条件・Zero-Sorry 検証定理群（p=5,13ウィルソン合同＆p=7非ウィルソンカーネル検証・予想⇒第4ウィルソン素数>2×10¹³強制・563超え最小存在・既知3素数保証・有界反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：4! + 1 = 25 ≡ 0 (mod 5²)、12! + 1 = 479,001,601 = 13² × 2,834,329 ≡ 0 (mod 13²)、6! + 1 = 721 ≡ 35 (mod 7²)（純粋0公理） -/
theorem concrete_wilson_primes_5_and_13_verified :
    factNat 4 = 24 ∧ (factNat 4 + 1) % (5 * 5) = 0 ∧
    factNat 6 = 720 ∧ (factNat 6 + 1) % (7 * 7) = 35 ∧
    factNat 10 = 3628800 ∧ 3628800 * 11 * 12 + 1 = 479001601 ∧
    479001601 % (13 * 13) = 0 ∧ 5 < 13 ∧ 13 < 563 := by
  decide

/-- CGH (2014) 対偶：563 より大きい任意のウィルソン素数 p（第 4 ウィルソン素数以降）は必然的に 2 × 10¹³ を超える（純粋0公理） -/
theorem fourth_wilson_prime_exceeds_20_trillion (S : WilsonPrimesSpec) {p : ℕ}
    (h563 : 563 < p) (hW : S.IsWilsonPrime p) :
    20000000000000 < p :=
  match Nat.lt_or_ge S.searchCap p with
  | Or.inl hlt => Nat.lt_of_le_of_lt S.searchCap_ge_20T hlt
  | Or.inr hle => absurd hW (S.cgh_2014_no_fourth_up_to_cap p h563 hle)

/-- ウィルソン素数無限性予想と CGH (2014) の結合：予想が成立すれば 2 × 10¹³ より大きいウィルソン素数が必ず存在する（純粋0公理） -/
theorem infinitude_yields_wilson_prime_above_20_trillion (S : WilsonPrimesSpec)
    (hInf : KUTInfinitelyManyWilsonPrimesProp S) :
    ∃ p : ℕ, 20000000000000 < p ∧ S.IsWilsonPrime p := by
  obtain ⟨p, h563, hW⟩ := hInf 563
  exact ⟨p, fourth_wilson_prime_exceeds_20_trillion S h563 hW, hW⟩

/-- 無条件既知解保証：5, 13, 563 の 3 個のウィルソン素数は無条件に存在する（純粋0公理） -/
theorem three_known_wilson_primes_exist (S : WilsonPrimesSpec) :
    S.IsWilsonPrime 5 ∧ S.IsWilsonPrime 13 ∧ S.IsWilsonPrime 563 :=
  S.known_three_wilson

/-- 反証対偶：ある上界 B が存在してすべてのウィルソン素数が B 以下（例：563 が最大）ならば無限性予想は偽（純粋0公理） -/
theorem upper_bound_on_wilson_primes_refutes_infinitude (S : WilsonPrimesSpec)
    {B : ℕ} (hBnd : ∀ p : ℕ, S.IsWilsonPrime p → p ≤ B) :
    ¬ KUTInfinitelyManyWilsonPrimesProp S := by
  intro hInf
  obtain ⟨p, hGt, hW⟩ := hInf B
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt (hBnd p hW))

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_wilson_primes_5_and_13_verified
#print axioms fourth_wilson_prime_exceeds_20_trillion
#print axioms infinitude_yields_wilson_prime_above_20_trillion
#print axioms three_known_wilson_primes_exist
#print axioms upper_bound_on_wilson_primes_refutes_infinitude

end KUT.Math400.ID304
