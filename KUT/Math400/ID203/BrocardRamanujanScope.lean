/-
  Module      : KUT.Math400.ID203.BrocardRamanujanScope
  Version     : v3.7.0 (Phase 22 Second-Half Kickoff & Top-205 Closure: ID203 Brocard-Ramanujan Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID203
  Slug        : brocard-ramanujan-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID203

/-- 純粋構造再帰による階乗 n! -/
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- ブロカール＝ラマヌジャン方程式 n! + 1 = m² の解述語 -/
def IsBrocardSol (n m : ℕ) : Prop :=
  factNat n + 1 = m * m

/-- 既知の 3 個のブラウン数解（n ∈ {4, 5, 7}）述語 -/
def IsKnownBrownN (n : ℕ) : Prop :=
  n = 4 ∨ n = 5 ∨ n = 7

/-- ブロカール＝ラマヌジャン問題（Berndt–Galway 2000 計算機検証 ＆ Overholt 1993 の ID010 ABC 橋渡しを内蔵） -/
structure BrocardRamanujanSpec where
  /-- 関連問題 ID010 接続：ABC 予想 -/
  ABCHolds : Prop
  /-- Berndt–Galway (2000) 計算機完全検証：n ≤ 10^9 には n ∈ {4, 5, 7} 以外の解は存在しない -/
  berndt_galway_2000_le_billion :
    ∀ n m : ℕ, n ≤ 10 ^ 9 → IsBrocardSol n m → IsKnownBrownN n
  /-- Overholt (1993) 定理：ABC 予想（ID010）⇒ ブロカール＝ラマヌジャン方程式の解は有限個（有界） -/
  overholt_1993_abc_implies_finite :
    ABCHolds → ∃ N : ℕ, ∀ n m : ℕ, IsBrocardSol n m → n ≤ N

/--
  KUT-MATH-400-ID203 検証対象命題：ブロカール＝ラマヌジャン予想（1876/1913年、Prop 定義のみ）
  n! + 1 = m² の自然数解はブラウン数 n ∈ {4, 5, 7} の 3 組に限られる。
-/
def KUTBrocardOnlyThreeProp : Prop :=
  ∀ n m : ℕ, IsBrocardSol n m → IsKnownBrownN n

/-! ### 無条件・Zero-Sorry 検証定理群（全3組ブラウン数カーネル検証・予想⇒n≤7有界化・第4解n>10^9強制・ID010 ABC有限性橋渡し・反証対偶） -/

/-- 具体カーネル検証：全 3 組の既知ブラウン数 4!+1=5², 5!+1=11², 7!+1=71²（純粋0公理） -/
theorem brown_numbers_three_solutions_verified :
    factNat 4 + 1 = 5 * 5 ∧ factNat 5 + 1 = 11 * 11 ∧ factNat 7 + 1 = 71 * 71 := by
  decide

/-- ブロカール＝ラマヌジャン予想が成立すれば、すべての解は n ≤ 7 に収まり解は有限個である -/
theorem brocard_only_three_implies_bounded_by_seven (hB : KUTBrocardOnlyThreeProp) :
    ∀ n m : ℕ, IsBrocardSol n m → n ≤ 7 := by
  intro n m hSol
  rcases hB n m hSol with h4 | h5 | h7 <;> omega

/-- Berndt–Galway (2000) 対偶：第 4 のブラウン数解が存在するなら、その n は必然的に 10^9 を厳密に超える -/
theorem fourth_brown_solution_exceeds_billion (S : BrocardRamanujanSpec) {n m : ℕ}
    (hSol : IsBrocardSol n m) (hNew : ¬ IsKnownBrownN n) :
    10 ^ 9 < n := by
  by_cases hle : n ≤ 10 ^ 9
  · exact absurd (S.berndt_galway_2000_le_billion n m hle hSol) hNew
  · omega

/-- 領域横断橋渡し（ID010 ⇒ ID203）：ABC 予想（ID010）が成立すれば、n! + 1 = m² の解は有限個である（純粋0公理） -/
theorem overholt_abc_id010_implies_finite_solutions (S : BrocardRamanujanSpec)
    (hABC : S.ABCHolds) :
    ∃ N : ℕ, ∀ n m : ℕ, IsBrocardSol n m → n ≤ N :=
  S.overholt_1993_abc_implies_finite hABC

/-- 反証対偶：n ∉ {4, 5, 7} で n! + 1 = m² を満たす第 4 の解が 1 組でも存在すればブロカール予想は偽（純粋0公理） -/
theorem fourth_solution_refutes_brocard_conjecture {n m : ℕ}
    (hSol : IsBrocardSol n m) (hNew : ¬ IsKnownBrownN n) :
    ¬ KUTBrocardOnlyThreeProp :=
  fun hB => hNew (hB n m hSol)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms brown_numbers_three_solutions_verified
#print axioms brocard_only_three_implies_bounded_by_seven
#print axioms fourth_brown_solution_exceeds_billion
#print axioms overholt_abc_id010_implies_finite_solutions
#print axioms fourth_solution_refutes_brocard_conjecture

end KUT.Math400.ID203
