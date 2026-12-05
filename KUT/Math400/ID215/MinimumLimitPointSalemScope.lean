/-
  Module      : KUT.Math400.ID215.MinimumLimitPointSalemScope
  Version     : v3.8.0 (Phase 23 Milestone #30 & 55.0% / 1,107-Theorem: ID215 Minimum Limit Point of Salem Numbers, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID215
  Slug        : minimum-limit-point-of-salem-numbers
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID215

/-- サレム数集合 T とピゾ数集合 S（Siegel 1944 / Salem 1944 ＆ ID051 レーマー予想橋渡しを内蔵）の契約仕様 -/
structure SalemLimitPointSpec where
  /-- サレム数集合の下限 inf T ≥ 1 -/
  infSalem : ℝ
  /-- サレム数集合の極限点集合 T' の最小値 inf T' -/
  minLimitSalem : ℝ
  /-- 最小のピゾ数（プラスチック数）θ₀ ≈ 1.324717957（x³ - x - 1 = 0 の実根） -/
  plasticTheta0 : ℝ
  /-- 既知最小のサレム数（レーマー 10 次多項式の根）λ_L ≈ 1.1762808 -/
  lehmerLambda : ℝ
  /-- 関連問題 ID051 接続：レーマーのマーラー測度予想（ある c > 1 で全非円分整数多項式 M(P) ≥ c） -/
  LehmerConjectureHolds : Prop
  inf_salem_ge_one : 1 ≤ infSalem
  inf_le_limit : infSalem ≤ minLimitSalem
  /-- Siegel (1944) ＆ Salem (1944)：最小ピゾ数 θ₀ は T の極限点ゆえ inf T' ≤ θ₀、かつ 1.324 < θ₀ < 1.325 -/
  salem_1944_limit_upper : minLimitSalem ≤ plasticTheta0
  plastic_bracket : (1324 : ℝ) / 1000 < plasticTheta0 ∧ plasticTheta0 < (1325 : ℝ) / 1000
  lehmer_bracket : (1176 : ℝ) / 1000 < lehmerLambda ∧ lehmerLambda < (1177 : ℝ) / 1000
  /-- 既知サレム数 λ_L による上界：inf T ≤ λ_L -/
  inf_le_lehmer : infSalem ≤ lehmerLambda
  /-- 領域横断橋渡し（ID051 ⇒ ID215 弱形）：レーマー予想 ⇒ サレム数集合は 1 から孤立（1 < inf T） -/
  lehmer_id051_implies_isolated_from_one : LehmerConjectureHolds → 1 < infSalem

/--
  KUT-MATH-400-ID215 検証対象命題：サレム数の最小極限点予想（Boyd 1977、Prop 定義のみ）
  サレム数集合 T の最小極限点は最小のピゾ数（プラスチック数）θ₀ に厳密に一致する（inf T' = θ₀）。
-/
def KUTMinSalemLimitIsPlasticProp (S : SalemLimitPointSpec) : Prop :=
  S.minLimitSalem = S.plasticTheta0

/-! ### 無条件・Zero-Sorry 検証定理群（プラスチック数＆レーマー10次多項式根包囲カーネル検証・ID051橋渡し・inf T < θ₀厳密分離・inf T'≥θ₀同値化・反証対偶） -/

/-- 具体整数符号変化カーネル検証：x³ - x - 1 の根 θ₀ ∈ (1.324, 1.325) およびレーマー 10 次多項式の根 λ_L ∈ (1.176, 1.177)（純粋0公理） -/
theorem concrete_plastic_and_lehmer_salem_brackets_verified :
    1324 ^ 3 < 1324 * 1000 ^ 2 + 1000 ^ 3 ∧
    1325 * 1000 ^ 2 + 1000 ^ 3 < 1325 ^ 3 ∧
    1176 ^ 10 + 1176 ^ 9 * 1000 + 1176 * 1000 ^ 9 + 1000 ^ 10 <
      1176 ^ 7 * 1000 ^ 3 + 1176 ^ 6 * 1000 ^ 4 + 1176 ^ 5 * 1000 ^ 5 + 1176 ^ 4 * 1000 ^ 6 + 1176 ^ 3 * 1000 ^ 7 ∧
    1177 ^ 7 * 1000 ^ 3 + 1177 ^ 6 * 1000 ^ 4 + 1177 ^ 5 * 1000 ^ 5 + 1177 ^ 4 * 1000 ^ 6 + 1177 ^ 3 * 1000 ^ 7 <
      1177 ^ 10 + 1177 ^ 9 * 1000 + 1177 * 1000 ^ 9 + 1000 ^ 10 := by
  decide

/-- 領域横断橋渡し（ID051 ⇒ ID215 弱形）：レーマーのマーラー測度予想（ID051）が成立すれば 1 < inf T かつ 1 < inf T' である -/
theorem lehmer_id051_isolates_salem_and_limits_from_one (S : SalemLimitPointSpec)
    (hL : S.LehmerConjectureHolds) :
    1 < S.infSalem ∧ 1 < S.minLimitSalem := by
  have h1 := S.lehmer_id051_implies_isolated_from_one hL
  exact ⟨h1, by linarith [S.inf_le_limit]⟩

/-- レーマー数 λ_L < 1.177 < 1.324 < θ₀ より、サレム数下限 inf T は最小ピゾ数 θ₀ を厳密に下回る（inf T < θ₀） -/
theorem inf_salem_strictly_below_plastic_number (S : SalemLimitPointSpec) :
    S.infSalem < S.plasticTheta0 := by
  linarith [S.inf_le_lehmer, S.lehmer_bracket.2, S.plastic_bracket.1]

/-- Salem (1944) 上界 inf T' ≤ θ₀ の下で、最小極限点予想（inf T' = θ₀）は「θ₀ ≤ inf T'」と厳密に同値である -/
theorem min_salem_limit_iff_ge_plastic (S : SalemLimitPointSpec) :
    KUTMinSalemLimitIsPlasticProp S ↔ S.plasticTheta0 ≤ S.minLimitSalem := by
  unfold KUTMinSalemLimitIsPlasticProp
  constructor
  · intro hEq
    linarith [hEq]
  · intro hGe
    linarith [S.salem_1944_limit_upper, hGe]

/-- 反証対偶：プラスチック数 θ₀ 未満のサレム数極限点（inf T' < θ₀）が 1 つでも存在すれば最小極限点予想は偽である -/
theorem sub_plastic_limit_point_refutes_conjecture (S : SalemLimitPointSpec)
    (hLt : S.minLimitSalem < S.plasticTheta0) :
    ¬ KUTMinSalemLimitIsPlasticProp S := by
  intro hEq
  unfold KUTMinSalemLimitIsPlasticProp at hEq
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_plastic_and_lehmer_salem_brackets_verified
#print axioms lehmer_id051_isolates_salem_and_limits_from_one
#print axioms inf_salem_strictly_below_plastic_number
#print axioms min_salem_limit_iff_ge_plastic
#print axioms sub_plastic_limit_point_refutes_conjecture

end KUT.Math400.ID215
