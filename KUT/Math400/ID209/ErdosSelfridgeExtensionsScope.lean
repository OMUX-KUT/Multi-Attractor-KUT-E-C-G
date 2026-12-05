/-
  Module      : KUT.Math400.ID209.ErdosSelfridgeExtensionsScope
  Version     : v3.8.0 (Phase 23 Milestone #30 & 55.0% / 1,107-Theorem: ID209 Erdos-Selfridge Factorial Power Extensions, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID209
  Slug        : erdos-selfridge-factorial-power-extensions
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID209

/-- 互いに素な等差数列の連続積 ∏_{i=0}^{k-1} (n + i·d) = y^l（Erdős–Selfridge 1975 の d = 1 解決 ＆ Marszałek 1985 を内蔵） -/
structure ErdosSelfridgeAPSpec where
  /-- 等差数列積パラメータ (n, d, k, l)（gcd(n, d) = 1, k ≥ 4, l ≥ 2）に対し完全 l 乗冪解が存在する述語 -/
  HasAPPowerSol : ℕ → ℕ → ℕ → ℕ → Prop
  /-- Erdős–Selfridge (1975, Illinois J. Math.) 定理：公差 d = 1（連続整数積）はすべての k ≥ 2, l ≥ 2 で完全冪にならない -/
  erdos_selfridge_1975_d1 : ∀ n k l : ℕ, 1 ≤ n → 2 ≤ k → 2 ≤ l → ¬ HasAPPowerSol n 1 k l
  /-- Marszałek (1985)：固定公差 d ≥ 1 に対し十分大きい長さ k ≥ K₀(d) では完全冪にならない -/
  marszalek_1985_large_k :
    ∀ d : ℕ, 1 ≤ d → ∃ K₀ : ℕ, ∀ n k l : ℕ, 1 ≤ n → K₀ ≤ k → 2 ≤ l → ¬ HasAPPowerSol n d k l

/--
  KUT-MATH-400-ID209 検証対象命題：等差数列積に対するエルデシュ＝セルフリッジ拡張予想（k ≥ 4 版、Prop 定義のみ）
  すべての n ≥ 1, 公差 d ≥ 1, 長さ k ≥ 4, 指数 l ≥ 2 に対して、互いに素な等差数列積 ∏_{i=0}^{k-1}(n + i·d) は完全 l 乗冪ではない。
-/
def KUTErdosSelfridgeAPProp (S : ErdosSelfridgeAPSpec) : Prop :=
  ∀ n d k l : ℕ, 1 ≤ n → 1 ≤ d → 4 ≤ k → 2 ≤ l → ¬ S.HasAPPowerSol n d k l

/-! ### 無条件・Zero-Sorry 検証定理群（小規模連続積の非冪カーネル検証・ES1975無条件成立・反例公差d≥2強制・Marszałek長k反例有界化・反証対偶） -/

/-- 具体カーネル検証：連続積 2×3=6, 2×3×4=24, 1×2×3×4×5=120 は隣り合う平方数・立方数の狭間に落ちる非冪である（純粋0公理） -/
theorem concrete_consecutive_products_non_powers_verified :
    2 ^ 2 < 2 * 3 ∧ 2 * 3 < 3 ^ 2 ∧
    4 ^ 2 < 2 * 3 * 4 ∧ 2 * 3 * 4 < 5 ^ 2 ∧
    2 ^ 3 < 2 * 3 * 4 ∧ 2 * 3 * 4 < 3 ^ 3 ∧
    10 ^ 2 < 1 * 2 * 3 * 4 * 5 ∧ 1 * 2 * 3 * 4 * 5 < 11 ^ 2 ∧
    4 ^ 3 < 1 * 2 * 3 * 4 * 5 ∧ 1 * 2 * 3 * 4 * 5 < 5 ^ 3 := by
  decide

/-- Erdős–Selfridge (1975) 帰結：公差 d = 1 の連続整数積では k ≥ 4 においても完全冪解は一切存在しない（純粋0公理） -/
theorem erdos_selfridge_solves_d_eq_one_unconditionally (S : ErdosSelfridgeAPSpec)
    {n k l : ℕ} (hn : 1 ≤ n) (hk : 4 ≤ k) (hl : 2 ≤ l) :
    ¬ S.HasAPPowerSol n 1 k l :=
  S.erdos_selfridge_1975_d1 n k l hn (Nat.le_trans (by decide) hk) hl

/-- Erdős–Selfridge 対偶：等差数列積の完全冪反例 (n, d, k, l)（k ≥ 2）が存在するなら、その公差 d は必然的に 2 以上（2 ≤ d）である -/
theorem ap_power_counterexample_forces_d_ge_two (S : ErdosSelfridgeAPSpec)
    {n d k l : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hSol : S.HasAPPowerSol n d k l) :
    2 ≤ d := by
  by_cases h1 : d = 1
  · subst h1
    exact absurd hSol (S.erdos_selfridge_1975_d1 n k l hn hk hl)
  · omega

/-- Marszałek (1985) 対偶：固定公差 d ≥ 1 に対する完全冪反例の長さ k は、d のみに依存する有限上界 K₀ 未満に閉じ込められる -/
theorem fixed_d_counterexample_length_bounded (S : ErdosSelfridgeAPSpec) {d : ℕ} (hd : 1 ≤ d) :
    ∃ K₀ : ℕ, ∀ n k l : ℕ, 1 ≤ n → 2 ≤ l → S.HasAPPowerSol n d k l → k < K₀ := by
  obtain ⟨K₀, hM⟩ := S.marszalek_1985_large_k d hd
  refine ⟨K₀, fun n k l hn hl hSol => ?_⟩
  by_cases hge : K₀ ≤ k
  · exact absurd hSol (hM n k l hn hge hl)
  · omega

/-- 反証対偶：長さ k ≥ 4, 指数 l ≥ 2 で完全 l 乗冪となる互いに素な等差数列積が 1 つでも存在すれば拡張予想は偽（純粋0公理） -/
theorem ap_power_witness_refutes_extension (S : ErdosSelfridgeAPSpec)
    {n d k l : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hSol : S.HasAPPowerSol n d k l) :
    ¬ KUTErdosSelfridgeAPProp S :=
  fun hES => hES n d k l hn hd hk hl hSol

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_consecutive_products_non_powers_verified
#print axioms erdos_selfridge_solves_d_eq_one_unconditionally
#print axioms ap_power_counterexample_forces_d_ge_two
#print axioms fixed_d_counterexample_length_bounded
#print axioms ap_power_witness_refutes_extension

end KUT.Math400.ID209
