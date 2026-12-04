/-
  Module      : KUT.Math400.ID019.HardyLittlewoodSecondScope
  Version     : v1.9.1 (Phase 4 Cluster: ID019 Hardy-Littlewood Second Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID019
  Slug        : hardy-littlewood-second-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Linarith

set_option maxRecDepth 200000

namespace KUT.Math400.ID019

/-- 計算可能な素数計数関数 π(n)（1..n の素数個数） -/
def primeCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => primeCount n + (if Nat.Prime (n + 1) then 1 else 0)

/--
  KUT-MATH-400-ID019 検証対象命題：ハーディ・リトルウッドの第2予想（劣加法性、Prop 定義のみ）
  すべての整数 x, y ≥ 2 に対して π(x + y) ≤ π(x) + π(y) が成立する。
-/
def KUTHardyLittlewoodSecondProp (pi : ℕ → ℕ) : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → pi (x + y) ≤ pi x + pi y

/-! ### 無条件・Zero-Sorry 検証定理群（Richards 1974 非両立性・対称性・倍加評価・基底検証・反証対偶） -/

/--
  Richards (1974) 非両立性構造定理：
  ある幅 x ≥ 2 と k > π(x) に対して、十分大きい y ≥ 2 で区間 (y, y + x] 内に k 個以上の素数が
  同時に出現するならば（第1予想から k = 447, x = 3159 で導かれる帰結）、第2予想は論理的に偽である。
-/
theorem richards_incompatibility_bridge (pi : ℕ → ℕ) {x y k : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hk_gt : pi x < k)
    (hDenseCluster : pi y + k ≤ pi (x + y)) :
    ¬ KUTHardyLittlewoodSecondProp pi := by
  intro hHL2
  have hSub := hHL2 x y hx hy
  omega

/-- 第2予想の劣加法条件は引数 (x, y) の交換に対して対称である -/
theorem hl2_symmetric (pi : ℕ → ℕ) (hHL2 : KUTHardyLittlewoodSecondProp pi)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    pi (y + x) ≤ pi y + pi x :=
  hHL2 y x hy hx

/-- 第2予想が成立すれば、任意の x ≥ 2 に対して倍加評価 π(2x) ≤ 2 π(x) が従う -/
theorem hl2_implies_doubling_bound (pi : ℕ → ℕ) (hHL2 : KUTHardyLittlewoodSecondProp pi)
    {x : ℕ} (hx : 2 ≤ x) :
    pi (2 * x) ≤ 2 * pi x := by
  have h2x : 2 * x = x + x := by omega
  rw [h2x]
  have h := hHL2 x x hx hx
  omega

/-- 初期小区間における素数計数関数 π(n) の計算検証と劣加法性の成立（π(2)=1, π(3)=2, π(5)=3, π(10)=4） -/
theorem primeCount_small_subadditivity_witnesses :
    primeCount 2 = 1 ∧ primeCount 3 = 2 ∧ primeCount 5 = 3 ∧ primeCount 10 = 4 ∧
    primeCount (2 + 3) ≤ primeCount 2 + primeCount 3 ∧
    primeCount (5 + 5) ≤ primeCount 5 + primeCount 5 := by
  decide

/-- 反証対偶：π(x) + π(y) < π(x + y) を満たす組 (x, y)（x, y ≥ 2）が1つでも存在すれば第2予想は偽 -/
theorem counterexample_pair_refutes_hl2 (pi : ℕ → ℕ) {x y : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hViol : pi x + pi y < pi (x + y)) :
    ¬ KUTHardyLittlewoodSecondProp pi := by
  intro hHL2
  have h := hHL2 x y hx hy
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms richards_incompatibility_bridge
#print axioms hl2_symmetric
#print axioms hl2_implies_doubling_bound
#print axioms primeCount_small_subadditivity_witnesses
#print axioms counterexample_pair_refutes_hl2

end KUT.Math400.ID019
