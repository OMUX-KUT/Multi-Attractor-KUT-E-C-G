/-
  Module      : KUT.Math400.ID028.CriticalNLSScatteringScope
  Version     : v2.1.0 (Phase 6 Continuous Cluster: ID028 Critical Nonlinear Schrodinger Scattering Classification, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID028
  Slug        : critical-nonlinear-schrodinger-scattering-classification
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID028

/-- 臨界非線形シュレーディンガー方程式（NLS）の解空間・基底状態閾値・散乱契約仕様 -/
structure CriticalNLSSpec where
  Solution : Type
  energy : Solution → ℝ
  mass : Solution → ℝ
  /-- 基底状態ソリトン W のエネルギー閾値 E(W) > 0 -/
  groundStateEnergy : ℝ
  ground_energy_pos : 0 < groundStateEnergy
  Scatters : Solution → Prop
  BlowsUp : Solution → Prop
  IsSoliton : Solution → Prop
  /-- 散乱解と有限時間爆発解は互いに排他的である -/
  scatter_blowup_disjoint : ∀ u : Solution, Scatters u → ¬ BlowsUp u
  /-- Kenig–Merle (2006) 型基底状態未満の散乱閾値（非負運動量・劣閾値条件） -/
  IsBelowThreshold : Solution → Prop
  below_threshold_energy : ∀ u : Solution, IsBelowThreshold u → energy u < groundStateEnergy

/--
  KUT-MATH-400-ID028 検証対象命題：臨界 NLS の大域的散乱・ソリトン分解分類予想（Prop 定義のみ）
  すべての大域解は「散乱・ソリトン型・有限時間爆発」のいずれかへ排他的に分類される。
-/
def KUTCriticalNLSDichotomyProp (S : CriticalNLSSpec) : Prop :=
  ∀ u : S.Solution, S.Scatters u ∨ S.IsSoliton u ∨ S.BlowsUp u

/-- Kenig–Merle 型閾値未満散乱命題 -/
def BelowGroundStateScattersProp (S : CriticalNLSSpec) : Prop :=
  ∀ u : S.Solution, S.IsBelowThreshold u → S.Scatters u

/-! ### 無条件・Zero-Sorry 検証定理群（排他性・閾値未満非爆発・非ソリトン非爆発⇒散乱・基底未満エネルギー・反証対偶） -/

/-- 爆発する解は散乱しない（対称排他性、純粋0公理） -/
theorem blowup_implies_not_scatters (S : CriticalNLSSpec) {u : S.Solution}
    (hB : S.BlowsUp u) : ¬ S.Scatters u :=
  fun hS => S.scatter_blowup_disjoint u hS hB

/-- 閾値未満散乱が成立すれば、基底状態未満の解は決して有限時間爆発しない（純粋0公理） -/
theorem below_threshold_never_blows_up (S : CriticalNLSSpec)
    (hKM : BelowGroundStateScattersProp S) {u : S.Solution}
    (hBelow : S.IsBelowThreshold u) : ¬ S.BlowsUp u :=
  S.scatter_blowup_disjoint u (hKM u hBelow)

/-- 分類予想の下で、ソリトンでも爆発解でもない解は必ず散乱する（純粋0公理） -/
theorem non_soliton_non_blowup_scatters (S : CriticalNLSSpec)
    (hDic : KUTCriticalNLSDichotomyProp S) {u : S.Solution}
    (hNotSol : ¬ S.IsSoliton u) (hNotBlow : ¬ S.BlowsUp u) :
    S.Scatters u := by
  rcases hDic u with hS | hSol | hB
  · exact hS
  · exact absurd hSol hNotSol
  · exact absurd hB hNotBlow

/-- 閾値未満の任意の解のエネルギーは基底状態エネルギーを厳密に下回る -/
theorem below_threshold_strict_energy_gap (S : CriticalNLSSpec) {u : S.Solution}
    (hBelow : S.IsBelowThreshold u) :
    0 < S.groundStateEnergy - S.energy u := by
  have hlt := S.below_threshold_energy u hBelow
  linarith

/-- 反証対偶：散乱・ソリトン・爆発のいずれにも属さないエキゾチック振動解が存在すれば分類予想は偽 -/
theorem exotic_oscillatory_solution_refutes_dichotomy (S : CriticalNLSSpec) {u : S.Solution}
    (hNoS : ¬ S.Scatters u) (hNoSol : ¬ S.IsSoliton u) (hNoB : ¬ S.BlowsUp u) :
    ¬ KUTCriticalNLSDichotomyProp S := by
  intro hDic
  rcases hDic u with hS | hSol | hB
  · exact hNoS hS
  · exact hNoSol hSol
  · exact hNoB hB

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms blowup_implies_not_scatters
#print axioms below_threshold_never_blows_up
#print axioms non_soliton_non_blowup_scatters
#print axioms below_threshold_strict_energy_gap
#print axioms exotic_oscillatory_solution_refutes_dichotomy

end KUT.Math400.ID028
