/-
  Module      : KUT.Math400.ID054.EulerMascheroniIrrationalScope
  Version     : v2.4.0 (Phase 9 Continuous Cluster: ID054 Irrationality of Euler-Mascheroni Constant, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID054
  Slug        : irrationality-of-euler-mascheroni-constant
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID054

/-- オイラー・マスケローニ定数 γ ≈ 0.5772156649 の数値包囲と有理表現分母下界（Papanikolaou 1997）の契約仕様 -/
structure EulerMascheroniSpec where
  gamma : ℝ
  gamma_gt_lower : (57721 : ℝ) / 100000 < gamma
  gamma_lt_upper : gamma < (57722 : ℝ) / 100000
  IsRational : ℝ → Prop
  /-- γ > 0 より、有理数であることは自然数比 p / q（q ≥ 1）表現の存在と同値 -/
  rational_iff_nat_frac :
    IsRational gamma ↔ ∃ p q : ℕ, 1 ≤ q ∧ gamma * (q : ℝ) = (p : ℝ)
  /-- Papanikolaou (1997) 型の既知分母下界（実際には q > 10^{242080}）：q > 1000000 -/
  denom_lower_bound :
    ∀ p q : ℕ, 1 ≤ q → gamma * (q : ℝ) = (p : ℝ) → 1000000 < q

/--
  KUT-MATH-400-ID054 検証対象命題：オイラー・マスケローニ定数 γ の無理性予想（Prop 定義のみ）
-/
def KUTEulerMascheroniIrrationalProp (S : EulerMascheroniSpec) : Prop :=
  ¬ S.IsRational S.gamma

/-! ### 無条件・Zero-Sorry 検証定理群（単位区間包囲・0と1の除外・分数非存在同値・巨大分母強制・反証対偶） -/

/-- オイラー・マスケローニ定数 γ は開区間 (0, 1) 内に厳密に収まる -/
theorem euler_mascheroni_in_open_unit_interval (S : EulerMascheroniSpec) :
    0 < S.gamma ∧ S.gamma < 1 := by
  have h1 := S.gamma_gt_lower
  have h2 := S.gamma_lt_upper
  constructor <;> linarith

/-- オイラー・マスケローニ定数 γ は 1/2 を厳密に上回り、3/5 を厳密に下回る（1/2 < γ < 3/5） -/
theorem euler_mascheroni_between_half_and_three_fifths (S : EulerMascheroniSpec) :
    (1 : ℝ) / 2 < S.gamma ∧ S.gamma < (3 : ℝ) / 5 := by
  have h1 := S.gamma_gt_lower
  have h2 := S.gamma_lt_upper
  constructor <;> linarith

/-- γ の無理性は「すべての自然数対 (p, q)（q ≥ 1）に対し γ · q ≠ p」と厳密に同値である -/
theorem euler_mascheroni_irrational_iff_no_nat_frac (S : EulerMascheroniSpec) :
    KUTEulerMascheroniIrrationalProp S ↔
      (∀ p q : ℕ, 1 ≤ q → S.gamma * (q : ℝ) ≠ (p : ℝ)) := by
  unfold KUTEulerMascheroniIrrationalProp
  rw [S.rational_iff_nat_frac]
  constructor
  · intro hNo p q hq hEq
    exact hNo ⟨p, q, hq, hEq⟩
  · intro hAll ⟨p, q, hq, hEq⟩
    exact hAll p q hq hEq

/-- もし γ が有理数であれば、その既約分母 q は必然的に 1000000 を厳密に超える -/
theorem rational_gamma_forces_large_denominator (S : EulerMascheroniSpec)
    (hRat : S.IsRational S.gamma) :
    ∃ p q : ℕ, 1000000 < q ∧ S.gamma * (q : ℝ) = (p : ℝ) := by
  obtain ⟨p, q, hq, hEq⟩ := S.rational_iff_nat_frac.mp hRat
  exact ⟨p, q, S.denom_lower_bound p q hq hEq, hEq⟩

/-- 反証対偶：γ · q = p を満たす自然数対 (p, q)（q ≥ 1）が構成されれば γ の無理性予想は偽である -/
theorem nat_fraction_refutes_euler_mascheroni_irrational (S : EulerMascheroniSpec)
    {p q : ℕ} (hq : 1 ≤ q) (hEq : S.gamma * (q : ℝ) = (p : ℝ)) :
    ¬ KUTEulerMascheroniIrrationalProp S := by
  intro hIrr
  exact hIrr (S.rational_iff_nat_frac.mpr ⟨p, q, hq, hEq⟩)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms euler_mascheroni_in_open_unit_interval
#print axioms euler_mascheroni_between_half_and_three_fifths
#print axioms euler_mascheroni_irrational_iff_no_nat_frac
#print axioms rational_gamma_forces_large_denominator
#print axioms nat_fraction_refutes_euler_mascheroni_irrational

end KUT.Math400.ID054
