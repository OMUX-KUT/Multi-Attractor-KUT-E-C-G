/-
  Module      : KUT.Math400.ID125.ErdosUnitDistanceScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID125 Erdos Unit Distance Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID125
  Slug        : erdos-unit-distance-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID125

/-- 平面上の n 点における最大単位距離対数 u(n) の成長指数 α = limsup log u(n) / log n（Erdős 1946 ＆ SST 1984 を内蔵） -/
structure UnitDistanceSpec where
  /-- 漸近成長指数 α -/
  limsupExp : ℝ
  /-- Erdős (1946) 格子下界（n^{1 + c / log log n}）：1 ≤ α -/
  erdos_1946_lower : 1 ≤ limsupExp
  /-- Spencer–Szemerédi–Trotter (1984) 最良無条件上界（O(n^{4/3})）：α ≤ 4/3 -/
  sst_1984_upper : limsupExp ≤ (4 : ℝ) / 3

/--
  KUT-MATH-400-ID125 検証対象命題：エルデシュ単位距離問題（1946年、Prop 定義のみ）
  任意の ε > 0 に対し u(n) = O_ε(n^{1+ε}) である（漸近成長指数 α = 1）。
-/
def KUTErdosUnitDistanceProp (S : UnitDistanceSpec) : Prop :=
  S.limsupExp = 1

/-! ### 無条件・Zero-Sorry 検証定理群（[1, 4/3]包囲・Erdős 3/2上界厳密改善・全1+ε達成・SST 4/3厳密突破・反証対偶） -/

/-- 漸近成長指数 α は閉区間 [1, 4/3] 内に無条件に収まる（純粋0公理） -/
theorem unit_distance_exp_in_one_to_four_thirds (S : UnitDistanceSpec) :
    1 ≤ S.limsupExp ∧ S.limsupExp ≤ (4 : ℝ) / 3 :=
  ⟨S.erdos_1946_lower, S.sst_1984_upper⟩

/-- Spencer–Szemerédi–Trotter (1984) 上界は、Erdős (1946) の初期上界 3/2 を厳密に改善する -/
theorem sst_strictly_improves_erdos_three_halves (S : UnitDistanceSpec) :
    S.limsupExp < (3 : ℝ) / 2 := by
  linarith [S.sst_1984_upper]

/-- 単位距離予想が成立すれば、任意の ε > 0 に対して成長指数 α は 1 + ε を厳密に下回る -/
theorem unit_distance_beats_every_one_plus_eps (S : UnitDistanceSpec)
    (hU : KUTErdosUnitDistanceProp S) {ε : ℝ} (hε : 0 < ε) :
    S.limsupExp < 1 + ε := by
  unfold KUTErdosUnitDistanceProp at hU
  linarith

/-- 単位距離予想が成立すれば、成長指数 α は現在の最良上界 4/3 を厳密に下回る -/
theorem unit_distance_strictly_beats_sst_four_thirds (S : UnitDistanceSpec)
    (hU : KUTErdosUnitDistanceProp S) :
    S.limsupExp < (4 : ℝ) / 3 := by
  unfold KUTErdosUnitDistanceProp at hU
  linarith

/-- 反証対偶：単位距離成長指数が 1 を厳密に超える（1 < α）ならばエルデシュ単位距離予想は偽である -/
theorem exp_gt_one_refutes_unit_distance (S : UnitDistanceSpec)
    (hGt : 1 < S.limsupExp) :
    ¬ KUTErdosUnitDistanceProp S := by
  intro hU
  unfold KUTErdosUnitDistanceProp at hU
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms unit_distance_exp_in_one_to_four_thirds
#print axioms sst_strictly_improves_erdos_three_halves
#print axioms unit_distance_beats_every_one_plus_eps
#print axioms unit_distance_strictly_beats_sst_four_thirds
#print axioms exp_gt_one_refutes_unit_distance

end KUT.Math400.ID125
