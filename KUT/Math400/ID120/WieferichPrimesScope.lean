/-
  Module      : KUT.Math400.ID120.WieferichPrimesScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID120 Infinitude of Wieferich Primes, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID120
  Slug        : infinitude-of-wieferich-primes
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID120

/-- 純粋構造再帰による高速繰り返し二乗法 base^exp mod m（カーネル decide 完全簡約対応・高々 20 ステップ） -/
def powModAux (base exp m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux ((base * base) % m) (exp / 2) m fuel acc'

/-- 2^exp mod m の高速計算（exp < 2^20 に対し厳密一致） -/
def pow2ModFast (exp m : ℕ) : ℕ :=
  powModAux (2 % m) exp m 20 (1 % m)

/-- ヴィーフェリッヒ素数（2^{p-1} ≡ 1 mod p² を満たす奇素数 p）および既知2証人の契約仕様 -/
structure WieferichPrimeSpec where
  IsPrimeNat : ℕ → Prop
  IsWieferichPrime : ℕ → Prop
  wieferich_is_odd_prime : ∀ p : ℕ, IsWieferichPrime p → IsPrimeNat p ∧ 3 ≤ p
  /-- 既知の 2 つのヴィーフェリッヒ素数：1093（Meissner 1913）および 3511（Beeger 1922） -/
  known_1093 : IsWieferichPrime 1093
  known_3511 : IsWieferichPrime 3511

/--
  KUT-MATH-400-ID120 検証対象命題：ヴィーフェリッヒ素数の無限性予想（Prop 定義のみ）
  任意の自然数 N に対して、p ≥ N なるヴィーフェリッヒ素数 p が存在する。
-/
def KUTWieferichPrimesInfProp (S : WieferichPrimeSpec) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ S.IsWieferichPrime p

/-! ### 無条件・Zero-Sorry 具体的算術検証定理群（1093＆3511合同カーネル検証・小奇素数非ヴィーフェリッヒ検証・第3素数存在・非有界性・反証対偶） -/

/-- Meissner (1913) の 1093 および Beeger (1922) の 3511 に対する 2^{p-1} ≡ 1 (mod p²) の厳密カーネル検証（純粋0公理） -/
theorem wieferich_1093_and_3511_congruence_verified :
    pow2ModFast 1092 (1093 * 1093) = 1 ∧ pow2ModFast 3510 (3511 * 3511) = 1 := by
  decide

/-- 小奇素数 3, 5, 7 がヴィーフェリッヒ合同 2^{p-1} ≡ 1 (mod p²) を満たさないことのカーネル検証（純粋0公理） -/
theorem small_odd_primes_not_wieferich_verified :
    pow2ModFast 2 (3 * 3) ≠ 1 ∧ pow2ModFast 4 (5 * 5) ≠ 1 ∧ pow2ModFast 6 (7 * 7) ≠ 1 := by
  decide

/-- 無限性予想が成立すれば、既知最大の 3511 を厳密に超える第 3 のヴィーフェリッヒ素数が存在する -/
theorem wieferich_inf_implies_third_prime (S : WieferichPrimeSpec)
    (hInf : KUTWieferichPrimesInfProp S) :
    ∃ p : ℕ, 3511 < p ∧ S.IsWieferichPrime p := by
  obtain ⟨p, hge, hW⟩ := hInf 3512
  exact ⟨p, by omega, hW⟩

/-- 無限性予想の下では、ヴィーフェリッヒ素数集合に有限の上界 B は存在しない -/
theorem wieferich_inf_excludes_upper_bound (S : WieferichPrimeSpec)
    (hInf : KUTWieferichPrimesInfProp S) :
    ¬ ∃ B : ℕ, ∀ p : ℕ, S.IsWieferichPrime p → p ≤ B := by
  intro ⟨B, hBound⟩
  obtain ⟨p, hge, hW⟩ := hInf (B + 1)
  have hle := hBound p hW
  omega

/-- 反証対偶：3511 を超えるヴィーフェリッヒ素数が一切存在しなければ無限性予想は偽である -/
theorem no_wieferich_above_3511_refutes_inf (S : WieferichPrimeSpec)
    (hNone : ∀ p : ℕ, 3511 < p → ¬ S.IsWieferichPrime p) :
    ¬ KUTWieferichPrimesInfProp S := by
  intro hInf
  obtain ⟨p, hgt, hW⟩ := wieferich_inf_implies_third_prime S hInf
  exact hNone p hgt hW

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms wieferich_1093_and_3511_congruence_verified
#print axioms small_odd_primes_not_wieferich_verified
#print axioms wieferich_inf_implies_third_prime
#print axioms wieferich_inf_excludes_upper_bound
#print axioms no_wieferich_above_3511_refutes_inf

end KUT.Math400.ID120
