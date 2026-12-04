/-
  Module      : KUT.Math400.ID055.CatalanConstantIrrationalScope
  Version     : v2.4.0 (Phase 9 Continuous Cluster: ID055 Irrationality of Catalan's Constant, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID055
  Slug        : irrationality-of-catalan-s-constant
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID055

/-- カタランの定数 G = β(2) = Σ_{n=0}^∞ (-1)^n / (2n+1)^2 ≈ 0.915965594 の契約仕様 -/
structure CatalanConstantSpec where
  G : ℝ
  G_gt_lower : (91596 : ℝ) / 100000 < G
  G_lt_upper : G < (91597 : ℝ) / 100000
  IsRational : ℝ → Prop
  IsTranscendental : ℝ → Prop
  /-- すべての超越数は無理数である -/
  transcendental_implies_irrational : ∀ x : ℝ, IsTranscendental x → ¬ IsRational x
  rational_iff_nat_frac :
    IsRational G ↔ ∃ p q : ℕ, 1 ≤ q ∧ G * (q : ℝ) = (p : ℝ)

/--
  KUT-MATH-400-ID055 検証対象命題：カタランの定数 G の無理性予想（Prop 定義のみ）
-/
def KUTCatalanIrrationalProp (S : CatalanConstantSpec) : Prop :=
  ¬ S.IsRational S.G

/-! ### 無条件・Zero-Sorry 検証定理群（単位区間包囲・9/10下界・超越性含意・分数非存在同値・反証対偶） -/

/-- カタランの定数 G は開区間 (0, 1) 内に厳密に収まる -/
theorem catalan_in_open_unit_interval (S : CatalanConstantSpec) :
    0 < S.G ∧ S.G < 1 := by
  have h1 := S.G_gt_lower
  have h2 := S.G_lt_upper
  constructor <;> linarith

/-- カタランの定数 G は 9 / 10 を厳密に上回る（9/10 < G < 1） -/
theorem catalan_strictly_above_nine_tenths (S : CatalanConstantSpec) :
    (9 : ℝ) / 10 < S.G := by
  linarith [S.G_gt_lower]

/-- カタランの定数 G が超越数であれば、その無理性予想が直ちに従う（純粋0公理） -/
theorem transcendental_catalan_implies_irrational (S : CatalanConstantSpec)
    (hTr : S.IsTranscendental S.G) :
    KUTCatalanIrrationalProp S :=
  S.transcendental_implies_irrational S.G hTr

/-- カタランの定数 G の無理性は「すべての自然数対 (p, q)（q ≥ 1）に対し G · q ≠ p」と同値である -/
theorem catalan_irrational_iff_no_nat_frac (S : CatalanConstantSpec) :
    KUTCatalanIrrationalProp S ↔
      (∀ p q : ℕ, 1 ≤ q → S.G * (q : ℝ) ≠ (p : ℝ)) := by
  unfold KUTCatalanIrrationalProp
  rw [S.rational_iff_nat_frac]
  constructor
  · intro hNo p q hq hEq
    exact hNo ⟨p, q, hq, hEq⟩
  · intro hAll ⟨p, q, hq, hEq⟩
    exact hAll p q hq hEq

/-- 反証対偶：G · q = p を満たす自然数対 (p, q)（q ≥ 1）が存在すればカタランの定数の無理性予想は偽である -/
theorem nat_fraction_refutes_catalan_irrational (S : CatalanConstantSpec)
    {p q : ℕ} (hq : 1 ≤ q) (hEq : S.G * (q : ℝ) = (p : ℝ)) :
    ¬ KUTCatalanIrrationalProp S := by
  intro hIrr
  exact hIrr (S.rational_iff_nat_frac.mpr ⟨p, q, hq, hEq⟩)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms catalan_in_open_unit_interval
#print axioms catalan_strictly_above_nine_tenths
#print axioms transcendental_catalan_implies_irrational
#print axioms catalan_irrational_iff_no_nat_frac
#print axioms nat_fraction_refutes_catalan_irrational

end KUT.Math400.ID055
