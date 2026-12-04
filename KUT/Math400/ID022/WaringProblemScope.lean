/-
  Module      : KUT.Math400.ID022.WaringProblemScope
  Version     : v2.0.0 (Phase 5 Continuous Cluster: ID022 Waring's Problem Exact Determination, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID022
  Slug        : waring-s-problem-exact-determination
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID022

/-- ウェアリング問題における古典的理想公式 g_ideal(k) = 2^k + ⌊(3/2)^k⌋ - 2 -/
def waringIdealG (k : ℕ) : ℕ :=
  2 ^ k + (3 ^ k / 2 ^ k) - 2

/-- ウェアリング数 g(k)（全自然数）および G(k)（十分大きい自然数）の契約仕様 -/
structure WaringSpec where
  g : ℕ → ℕ
  G : ℕ → ℕ
  /-- 漸近ウェアリング数は大域ウェアリング数を超えない（G(k) ≤ g(k)） -/
  G_le_g : ∀ k : ℕ, 1 ≤ k → G k ≤ g k
  /-- Euler (1772) の古典的下界：g(k) ≥ 2^k + ⌊(3/2)^k⌋ - 2 -/
  euler_lower_bound : ∀ k : ℕ, 1 ≤ k → waringIdealG k ≤ g k

/--
  KUT-MATH-400-ID022 検証対象命題：全指数 k ≥ 1 における理想公式 g(k) = 2^k + ⌊(3/2)^k⌋ - 2（Prop 定義のみ）
-/
def KUTWaringIdealFormulaProp (W : WaringSpec) : Prop :=
  ∀ k : ℕ, 1 ≤ k → W.g k = waringIdealG k

/-! ### 無条件・Zero-Sorry 検証定理群（既知古典値 k=1..6・G(k)上界・平方数下界・反証対偶） -/

/-- 古典的確定値 k = 1..4 における理想公式値（Lagrange g(2)=4, Wieferich g(3)=9, Balasubramanian-Deshouillers-Dress g(4)=19） -/
theorem waring_ideal_values_k1_to_k4 :
    waringIdealG 1 = 1 ∧ waringIdealG 2 = 4 ∧ waringIdealG 3 = 9 ∧ waringIdealG 4 = 19 := by
  decide

/-- 高次確定値 k = 5, 6 における理想公式値（Chen 1964: g(5)=37, Pillai 1940: g(6)=73） -/
theorem waring_ideal_values_k5_and_k6 :
    waringIdealG 5 = 37 ∧ waringIdealG 6 = 73 := by
  decide

/-- 理想公式が成立すれば、任意の k ≥ 1 に対し漸近ウェアリング数 G(k) は理想値以下となる -/
theorem waring_G_le_ideal_under_formula (W : WaringSpec)
    (hW : KUTWaringIdealFormulaProp W) {k : ℕ} (hk : 1 ≤ k) :
    W.G k ≤ waringIdealG k := by
  have h1 := W.G_le_g k hk
  have h2 := hW k hk
  omega

/-- オイラー下界から k = 2（平方和）では無条件に 4 ≤ g(2)（例：7 = 4+1+1+1）が従う -/
theorem waring_squares_lower_bound_four (W : WaringSpec) :
    4 ≤ W.g 2 := by
  have hlo := W.euler_lower_bound 2 (by omega)
  have h4 : waringIdealG 2 = 4 := by decide
  omega

/-- 反証対偶：ある k ≥ 1 で理想値を厳密に超える g(k) が存在すれば理想公式予想は偽である -/
theorem exceeding_ideal_refutes_waring_formula (W : WaringSpec) {k : ℕ}
    (hk : 1 ≤ k) (hGt : waringIdealG k < W.g k) :
    ¬ KUTWaringIdealFormulaProp W := by
  intro hW
  have hEq := hW k hk
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms waring_ideal_values_k1_to_k4
#print axioms waring_ideal_values_k5_and_k6
#print axioms waring_G_le_ideal_under_formula
#print axioms waring_squares_lower_bound_four
#print axioms exceeding_ideal_refutes_waring_formula

end KUT.Math400.ID022
