/-
  Module      : KUT.Math400.ID213.MultiplicativePersistenceScope
  Version     : v3.8.0 (Phase 23 Milestone #30 & 55.0% / 1,107-Theorem: ID213 Boundedness of Multiplicative Persistence, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID213
  Slug        : boundedness-of-multiplicative-persistence
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID213

/-- fuel 付き純粋構造再帰による 10 進各桁積（大整数も GMP 除算で高速簡約） -/
def digitProdAux (n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n < 10 then n else (n % 10) * digitProdAux (n / 10) fuel

/-- fuel 付き純粋構造再帰による 10 進乗法持続性（1 桁に到達するまでの反復回数） -/
def multPersAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if n < 10 then 0 else 1 + multPersAux (digitProdAux n 20) fuel

/-- 10 進乗法持続性関数 P₁₀(n)（Sloane 1973 の世界記録 P₁₀(277777788888899) = 11 を内蔵）の契約仕様 -/
structure MultPersistenceSpec where
  pers10 : ℕ → ℕ
  /-- Sloane (1973) 記録：最小の持続性 11 整数 277777788888899 は P₁₀ = 11 を達成する -/
  sloane_1973_record_11 : pers10 277777788888899 = 11

/--
  KUT-MATH-400-ID213 検証対象命題：10 進乗法持続性の有界性予想（Sloane 1973、Prop 定義のみ）
  ある絶対有限定数 B が存在し、すべての自然数 n に対して P₁₀(n) ≤ B である。
-/
def KUTMultPersistenceBoundedProp (S : MultPersistenceSpec) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, S.pers10 n ≤ B

/-! ### 無条件・Zero-Sorry 検証定理群（39/77/679＆世界記録277777788888899=11カーネル検証・有効上界B≥11強制・上方単調性・有界時11以上証人・非有界反証対偶） -/

/-- 具体カーネル検証：P₁₀(39)=3, P₁₀(77)=4, P₁₀(679)=5 および世界記録 P₁₀(277777788888899) = 11（純粋0公理） -/
theorem sloane_record_eleven_and_small_chains_verified :
    multPersAux 39 15 = 3 ∧
    multPersAux 77 15 = 4 ∧
    multPersAux 679 15 = 5 ∧
    multPersAux 277777788888899 15 = 11 := by
  decide

/-- Sloane (1973) 帰結：すべての自然数の乗法持続性を抑えるいかなる有効上界 B も必然的に 11 以上（11 ≤ B）である（純粋0公理） -/
theorem valid_persistence_bound_at_least_eleven (S : MultPersistenceSpec) {B : ℕ}
    (hB : ∀ n : ℕ, S.pers10 n ≤ B) :
    11 ≤ B := by
  have hle := hB 277777788888899
  rw [S.sloane_1973_record_11] at hle
  exact hle

/-- 有効上界定数の上方単調性：B ≤ B' かつ B が乗法持続性の有効上界ならば B' も有効上界である（純粋0公理） -/
theorem persistence_bound_monotone_upward (S : MultPersistenceSpec) {B B' : ℕ}
    (hle : B ≤ B') (hB : ∀ n : ℕ, S.pers10 n ≤ B) :
    ∀ n : ℕ, S.pers10 n ≤ B' :=
  fun n => Nat.le_trans (hB n) hle

/-- 有界性予想が成立すれば、11 ≤ B かつすべての n で P₁₀(n) ≤ B を満たす定数 B が存在する（純粋0公理） -/
theorem boundedness_yields_bound_at_least_eleven (S : MultPersistenceSpec)
    (hBnd : KUTMultPersistenceBoundedProp S) :
    ∃ B : ℕ, 11 ≤ B ∧ ∀ n : ℕ, S.pers10 n ≤ B := by
  obtain ⟨B, hB⟩ := hBnd
  exact ⟨B, valid_persistence_bound_at_least_eleven S hB, hB⟩

/-- 反証対偶：任意の B に対して P₁₀(n) > B となる自然数 n が存在すれば乗法持続性の有界性予想は偽である -/
theorem unbounded_persistence_refutes_conjecture (S : MultPersistenceSpec)
    (hUnb : ∀ B : ℕ, ∃ n : ℕ, B < S.pers10 n) :
    ¬ KUTMultPersistenceBoundedProp S := by
  intro ⟨B, hB⟩
  obtain ⟨n, hgt⟩ := hUnb B
  have hle := hB n
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms sloane_record_eleven_and_small_chains_verified
#print axioms valid_persistence_bound_at_least_eleven
#print axioms persistence_bound_monotone_upward
#print axioms boundedness_yields_bound_at_least_eleven
#print axioms unbounded_persistence_refutes_conjecture

end KUT.Math400.ID213
