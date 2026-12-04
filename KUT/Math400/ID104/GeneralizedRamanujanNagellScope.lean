/-
  Module      : KUT.Math400.ID104.GeneralizedRamanujanNagellScope
  Version     : v2.8.0 (Phase 13 Continuous Cluster: ID104 Generalized Ramanujan-Nagell Equation Classification, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID104
  Slug        : generalized-ramanujan-nagell-equation-classification
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID104

/-- 古典ラマヌジャン・ナーゲル方程式 x² + 7 = 2^n の自然数解述語 -/
def IsClassicalRNSolution (x n : ℕ) : Prop :=
  x * x + 7 = 2 ^ n

/-- 一般化ラマヌジャン・ナーゲル方程式 x² + D = k^n の解個数上界（Apéry / Beukers / Bugeaud–Shorey 分類）の契約仕様 -/
structure GeneralizedRNSpec where
  IsValidParam : ℕ → ℕ → Prop
  solutionCount : ℕ → ℕ → ℕ
  /-- 既知の有限例外族（古典 (D=7, k=2) の 5 解を含む） -/
  IsExceptionalParam : ℕ → ℕ → Prop
  classical_param_valid : IsValidParam 7 2
  classical_nagell_five_solutions : solutionCount 7 2 = 5

/--
  KUT-MATH-400-ID104 検証対象命題：一般化ラマヌジャン・ナーゲル方程式の完全解個数分類（Prop 定義のみ）
  すべての有効パラメータ (D, k) に対し、既知例外族を除けば正整数解の個数は高々 2 である。
-/
def KUTGeneralizedRNClassificationProp (S : GeneralizedRNSpec) : Prop :=
  ∀ D k : ℕ, S.IsValidParam D k → S.solutionCount D k ≤ 2 ∨ S.IsExceptionalParam D k

/-! ### 無条件・Zero-Sorry 検証定理群（古典5解完全計算検証・古典例外強制・非例外上界2・3解例外強制・反証対偶） -/

/-- Nagell (1948) 古典方程式 x² + 7 = 2^n の全 5 解 (1,3), (3,4), (5,5), (11,7), (181,15) の厳密カーネル検証（純粋0公理） -/
theorem classical_rn_five_exact_solutions :
    IsClassicalRNSolution 1 3 ∧ IsClassicalRNSolution 3 4 ∧
    IsClassicalRNSolution 5 5 ∧ IsClassicalRNSolution 11 7 ∧
    IsClassicalRNSolution 181 15 := by
  unfold IsClassicalRNSolution
  decide

/-- 分類予想の下では、古典パラメータ (D = 7, k = 2) は 5 解を持つため必然的に例外族に分類される -/
theorem classification_forces_classical_7_2_exceptional (S : GeneralizedRNSpec)
    (hCl : KUTGeneralizedRNClassificationProp S) :
    S.IsExceptionalParam 7 2 := by
  rcases hCl 7 2 S.classical_param_valid with hLe2 | hExc
  · have h5 := S.classical_nagell_five_solutions
    omega
  · exact hExc

/-- 分類予想の下では、例外族に属さない任意の有効パラメータ (D, k) の解個数は高々 2 である（純粋0公理） -/
theorem gen_rn_non_exceptional_at_most_two (S : GeneralizedRNSpec)
    (hCl : KUTGeneralizedRNClassificationProp S) {D k : ℕ}
    (hVal : S.IsValidParam D k) (hNotExc : ¬ S.IsExceptionalParam D k) :
    S.solutionCount D k ≤ 2 := by
  rcases hCl D k hVal with hLe2 | hExc
  · exact hLe2
  · exact absurd hExc hNotExc

/-- 分類予想の下では、3 個以上の解を持つ有効パラメータ (D, k) は必ず例外族に属する -/
theorem gen_rn_three_solutions_forces_exceptional (S : GeneralizedRNSpec)
    (hCl : KUTGeneralizedRNClassificationProp S) {D k : ℕ}
    (hVal : S.IsValidParam D k) (hGe3 : 3 ≤ S.solutionCount D k) :
    S.IsExceptionalParam D k := by
  rcases hCl D k hVal with hLe2 | hExc
  · omega
  · exact hExc

/-- 反証対偶：例外族に属さない有効パラメータ (D, k) で 3 個以上の解が見つかれば一般化 RN 分類予想は偽である -/
theorem non_exceptional_three_solutions_refutes_gen_rn (S : GeneralizedRNSpec) {D k : ℕ}
    (hVal : S.IsValidParam D k) (hNotExc : ¬ S.IsExceptionalParam D k)
    (hGe3 : 3 ≤ S.solutionCount D k) :
    ¬ KUTGeneralizedRNClassificationProp S := by
  intro hCl
  exact hNotExc (gen_rn_three_solutions_forces_exceptional S hCl hVal hGe3)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms classical_rn_five_exact_solutions
#print axioms classification_forces_classical_7_2_exceptional
#print axioms gen_rn_non_exceptional_at_most_two
#print axioms gen_rn_three_solutions_forces_exceptional
#print axioms non_exceptional_three_solutions_refutes_gen_rn

end KUT.Math400.ID104
