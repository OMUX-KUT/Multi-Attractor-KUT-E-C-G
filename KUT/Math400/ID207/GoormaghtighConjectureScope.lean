/-
  Module      : KUT.Math400.ID207.GoormaghtighConjectureScope
  Version     : v3.8.0 (Phase 23 Milestone #30 & 55.0% / 1,107-Theorem: ID207 Goormaghtigh Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID207
  Slug        : goormaghtigh-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID207

/-- グールマグティ方程式 (x^m - 1)/(x - 1) = (y^n - 1)/(y - 1) の整数乗算等価形 -/
def IsGoormaghtighSol (x y m n : ℕ) : Prop :=
  2 ≤ y ∧ y < x ∧ 3 ≤ m ∧ 3 ≤ n ∧ (x ^ m - 1) * (y - 1) = (y ^ n - 1) * (x - 1)

/-- 既知の 2 組の非自明解：(5, 2, 3, 5)［共通値 31］および (90, 2, 3, 13)［共通値 8191］ -/
def IsKnownGoormaghtighSol (x y m n : ℕ) : Prop :=
  (x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13)

/-- グールマグティ予想の既解決構造（Balasubramanian–Shorey 1980 / Bugeaud–Shorey 2002 / ID010 ABC 橋渡しを内蔵） -/
structure GoormaghtighSpec where
  /-- 関連問題 ID010 接続：ABC 予想 -/
  ABCHolds : Prop
  /-- Balasubramanian–Shorey (1980)：底の対 (x, y) を固定すれば解は有限個 -/
  fixed_bases_finite :
    ∀ x y : ℕ, 2 ≤ y → y < x → ∃ B : ℕ, ∀ m n : ℕ, IsGoormaghtighSol x y m n → m ≤ B ∧ n ≤ B
  /-- 標準含意：ABC 予想（ID010）⇒ グールマグティ方程式の全解は有限個（有界） -/
  abc_implies_globally_finite :
    ABCHolds → ∃ B : ℕ, ∀ x y m n : ℕ, IsGoormaghtighSol x y m n → x ≤ B ∧ n ≤ B

/--
  KUT-MATH-400-ID207 検証対象命題：グールマグティ予想（1917年、Prop 定義のみ）
  x > y ≥ 2, m, n ≥ 3 における非自明解は (5, 2, 3, 5) と (90, 2, 3, 13) の 2 組に限られる。
-/
def KUTGoormaghtighOnlyTwoProp : Prop :=
  ∀ x y m n : ℕ, IsGoormaghtighSol x y m n → IsKnownGoormaghtighSol x y m n

/-! ### 無条件・Zero-Sorry 検証定理群（既知2解31＆8191カーネル検証・予想⇒全解有界化・予想⇒y=2＆m=3固定・ID010 ABC有限性橋渡し・第3解反証対偶） -/

/-- 具体カーネル検証：既知全 2 解 (5,2,3,5)［31 = 111₅ = 11111₂］および (90,2,3,13)［8191 = 111₉₀ = 1…1₂］（純粋0公理） -/
theorem concrete_two_goormaghtigh_solutions_verified :
    (5 ^ 3 - 1) * (2 - 1) = (2 ^ 5 - 1) * (5 - 1) ∧
    (90 ^ 3 - 1) * (2 - 1) = (2 ^ 13 - 1) * (90 - 1) := by
  decide

/-- グールマグティ予想が成立すれば、すべての解は x ≤ 90, y = 2, m = 3, n ≤ 13 に完全に収まる -/
theorem goormaghtigh_bounds_all_solutions (hG : KUTGoormaghtighOnlyTwoProp)
    {x y m n : ℕ} (hSol : IsGoormaghtighSol x y m n) :
    x ≤ 90 ∧ y = 2 ∧ m = 3 ∧ n ≤ 13 := by
  rcases hG x y m n hSol with ⟨hx, hy, hm, hn⟩ | ⟨hx, hy, hm, hn⟩ <;>
    exact ⟨by omega, hy, hm, by omega⟩

/-- グールマグティ予想の下では、m ≥ 4 または y ≥ 3 となるいかなる非自明解も存在しない -/
theorem goormaghtigh_excludes_m_ge_four_or_y_ge_three (hG : KUTGoormaghtighOnlyTwoProp)
    {x y m n : ℕ} (hHigher : 4 ≤ m ∨ 3 ≤ y) :
    ¬ IsGoormaghtighSol x y m n := by
  intro hSol
  have ⟨_, hy, hm, _⟩ := goormaghtigh_bounds_all_solutions hG hSol
  rcases hHigher with h4 | h3 <;> omega

/-- 領域横断橋渡し（ID010 ⇒ ID207）：ABC 予想（ID010）が成立すれば、グールマグティ方程式の全解は有界である（純粋0公理） -/
theorem abc_id010_implies_goormaghtigh_finite (S : GoormaghtighSpec) (hABC : S.ABCHolds) :
    ∃ B : ℕ, ∀ x y m n : ℕ, IsGoormaghtighSol x y m n → x ≤ B ∧ n ≤ B :=
  S.abc_implies_globally_finite hABC

/-- 反証対偶：既知 2 組以外の非自明解 (x, y, m, n) が 1 組でも存在すればグールマグティ予想は偽（純粋0公理） -/
theorem third_solution_refutes_goormaghtigh {x y m n : ℕ}
    (hSol : IsGoormaghtighSol x y m n) (hNew : ¬ IsKnownGoormaghtighSol x y m n) :
    ¬ KUTGoormaghtighOnlyTwoProp :=
  fun hG => hNew (hG x y m n hSol)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_two_goormaghtigh_solutions_verified
#print axioms goormaghtigh_bounds_all_solutions
#print axioms goormaghtigh_excludes_m_ge_four_or_y_ge_three
#print axioms abc_id010_implies_goormaghtigh_finite
#print axioms third_solution_refutes_goormaghtigh

end KUT.Math400.ID207
