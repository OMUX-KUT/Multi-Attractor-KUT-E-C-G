/-
  Module      : KUT.Math400.ID026.SupercriticalSQGScope
  Version     : v2.0.0 (Phase 5 Continuous Cluster: ID026 Supercritical SQG Regularity, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID026
  Slug        : supercritical-surface-quasi-geostrophic-regularity
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID026

/-- 分数階散逸 (-Δ)^α 付き表面準地衡流（SQG）方程式のレジーム契約仕様 -/
structure SQGSystemSpec where
  /-- 散逸指数 α ∈ (0, 1] -/
  alpha : ℝ
  alpha_pos : 0 < alpha
  alpha_le_one : alpha ≤ 1
  /-- 滑らかな初期温度場からの大域的正則解の存在述語 -/
  IsGloballyRegular : Prop

/-- 劣臨界レジーム（α > 1/2：大域正則性は古典的に解決済み） -/
def IsSubcritical (S : SQGSystemSpec) : Prop :=
  (1 : ℝ) / 2 < S.alpha

/-- 臨界レジーム（α = 1/2：Kiselev–Nazarov–Volberg 2007 / Caffarelli–Vasseur 2010 により解決済み） -/
def IsCritical (S : SQGSystemSpec) : Prop :=
  S.alpha = (1 : ℝ) / 2

/-- 超臨界レジーム（0 < α < 1/2：未解決領域） -/
def IsSupercritical (S : SQGSystemSpec) : Prop :=
  S.alpha < (1 : ℝ) / 2

/--
  KUT-MATH-400-ID026 検証対象命題：超臨界 SQG 方程式（0 < α < 1/2）の大域的正則性（Prop 定義のみ）
-/
def KUTSupercriticalSQGRegularityProp : Prop :=
  ∀ S : SQGSystemSpec, IsSupercritical S → S.IsGloballyRegular

/-! ### 無条件・Zero-Sorry 検証定理群（3レジーム三分法・排他性・解決済領域同値・区間評価・反証対偶） -/

/-- 任意の散逸 SQG 系は「超臨界・臨界・劣臨界」の厳密に3レジームのいずれかに分類される -/
theorem sqg_regime_trichotomy (S : SQGSystemSpec) :
    IsSupercritical S ∨ IsCritical S ∨ IsSubcritical S :=
  lt_trichotomy S.alpha ((1 : ℝ) / 2)

/-- 超臨界レジーム（α < 1/2）は、既解決の臨界・劣臨界レジームの双方と排他的である -/
theorem sqg_supercritical_disjoint_resolved_regimes (S : SQGSystemSpec)
    (hSup : IsSupercritical S) :
    ¬ IsCritical S ∧ ¬ IsSubcritical S := by
  unfold IsSupercritical at hSup
  unfold IsCritical IsSubcritical
  constructor <;> linarith

/-- 既解決領域（臨界または劣臨界）は条件 α ≥ 1/2 と厳密に同値である -/
theorem sqg_resolved_regimes_iff_ge_half (S : SQGSystemSpec) :
    (IsCritical S ∨ IsSubcritical S) ↔ (1 : ℝ) / 2 ≤ S.alpha := by
  unfold IsCritical IsSubcritical
  constructor
  · intro h
    rcases h with hEq | hLt <;> linarith
  · intro hGe
    rcases lt_or_eq_of_le hGe with hLt | hEq
    · exact Or.inr hLt
    · exact Or.inl hEq.symm

/-- 超臨界レジームの散逸指数 α は開区間 (0, 1/2) 内に厳密に収まる -/
theorem supercritical_alpha_open_interval (S : SQGSystemSpec)
    (hSup : IsSupercritical S) :
    0 < S.alpha ∧ S.alpha < (1 : ℝ) / 2 :=
  ⟨S.alpha_pos, hSup⟩

/-- 反証対偶：ある超臨界指数 α ∈ (0, 1/2) で有限時間特異点が生じるならば超臨界 SQG 大域正則性予想は偽 -/
theorem finite_time_singularity_refutes_supercritical_sqg (S : SQGSystemSpec)
    (hSup : IsSupercritical S) (hSing : ¬ S.IsGloballyRegular) :
    ¬ KUTSupercriticalSQGRegularityProp := by
  intro hReg
  exact hSing (hReg S hSup)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms sqg_regime_trichotomy
#print axioms sqg_supercritical_disjoint_resolved_regimes
#print axioms sqg_resolved_regimes_iff_ge_half
#print axioms supercritical_alpha_open_interval
#print axioms finite_time_singularity_refutes_supercritical_sqg

end KUT.Math400.ID026
