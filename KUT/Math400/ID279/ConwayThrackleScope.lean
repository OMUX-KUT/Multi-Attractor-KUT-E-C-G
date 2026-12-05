/-
  Module      : KUT.Math400.ID279.ConwayThrackleScope
  Version     : v4.5.0 (Phase 30 Milestone #37, 72.5% Coverage & 3rd Consecutive 50/50 Pure 0-Axiom Batch: ID279 Conway's Thrackle Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID279
  Slug        : conway-s-thrackle-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID279

/-- 平面スラックル描画（すべての辺対が共有端点または 1 交点でちょうど 1 回交わる：Woodall / Cairns–Nikolayevsky / Xu 2017 を内蔵） -/
structure ConwayThrackleSpec where
  Thrackle : Type
  numVerts : Thrackle → ℕ
  numEdges : Thrackle → ℕ
  /-- 直線辺スラックル（linear thrackle：Perles / Woodall で |E| ≤ |V| 完全解決済）述語 -/
  IsLinearThrackle : Thrackle → Prop
  /-- x-単調スラックル（Pach–Sterling 2011 で |E| ≤ |V| 解決済）述語 -/
  IsXMonotone : Thrackle → Prop
  /-- Woodall / Perles：直線スラックルでは |E| ≤ |V| -/
  linear_thrackle_solved : ∀ T : Thrackle, IsLinearThrackle T → numEdges T ≤ numVerts T
  /-- Pach–Sterling (2011)：x-単調スラックルでは |E| ≤ |V| -/
  x_monotone_solved : ∀ T : Thrackle, IsXMonotone T → numEdges T ≤ numVerts T
  /-- Xu (2017) 既知最良上界（10,000 倍整数尺度）：10,000 · |E| ≤ 13,984 · |V|（|E| ≤ 1.3984 |V|） -/
  xu_2017_upper : ∀ T : Thrackle, 10000 * numEdges T ≤ 13984 * numVerts T

/--
  KUT-MATH-400-ID279 検証対象命題：コンウェイのスラックル予想（Conway ~1969、Prop 定義のみ）
  すべての平面スラックル描画 T に対して、辺数は頂点数以下（|E| ≤ |V|）である。
-/
def KUTConwayThrackleProp (S : ConwayThrackleSpec) : Prop :=
  ∀ T : S.Thrackle, S.numEdges T ≤ S.numVerts T

/-! ### 無条件・Zero-Sorry 検証定理群（コンウェイ1.0対Xu/CN/LPS上界列カーネル検証・直線＆x-単調統合・Xu上界⇒2|V|未満・反例の非直線＆非単調強制・反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：辺・頂点比上界の歴代改善列 1.0000（Conway 予想）< 1.3984（Xu 2017）< 1.5000（CN 2000）< 2.0000（LPS 1997）（純粋0公理） -/
theorem concrete_thrackle_bound_progression_verified :
    10000 < 13984 ∧ 13984 < 15000 ∧ 15000 < 20000 := by
  decide

/-- 既解決クラス統合：直線スラックル（Perles / Woodall）または x-単調スラックル（Pach–Sterling 2011）は無条件に |E| ≤ |V|（純粋0公理） -/
theorem linear_or_x_monotone_satisfies_conway (S : ConwayThrackleSpec) {T : S.Thrackle}
    (hKnown : S.IsLinearThrackle T ∨ S.IsXMonotone T) :
    S.numEdges T ≤ S.numVerts T := by
  rcases hKnown with hLin | hMon
  · exact S.linear_thrackle_solved T hLin
  · exact S.x_monotone_solved T hMon

/-- Xu (2017) 帰結：すべての平面スラックルは 10,000 · |E| ≤ 15,000 · |V|（Cairns–Nikolayevsky 3/2 境界）を無条件に満たす（純粋0公理） -/
theorem xu_2017_implies_cairns_nikolayevsky_bound (S : ConwayThrackleSpec) (T : S.Thrackle) :
    10000 * S.numEdges T ≤ 15000 * S.numVerts T :=
  Nat.le_trans (S.xu_2017_upper T) (Nat.mul_le_mul_right (S.numVerts T) (by decide))

/-- 既解決対偶：|V| < |E| となる反例スラックル T は直線スラックルでも x-単調スラックルでもない（純粋0公理） -/
theorem thrackle_counterexample_escapes_linear_and_monotone (S : ConwayThrackleSpec)
    {T : S.Thrackle} (hGt : S.numVerts T < S.numEdges T) :
    ¬ S.IsLinearThrackle T ∧ ¬ S.IsXMonotone T :=
  ⟨fun hLin => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt (S.linear_thrackle_solved T hLin)),
   fun hMon => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt (S.x_monotone_solved T hMon))⟩

/-- 反証対偶：頂点数より真に多い辺を持つ平面スラックル（|V| < |E|）が 1 つでも構成されればコンウェイ予想は偽（純粋0公理） -/
theorem overdense_thrackle_refutes_conway (S : ConwayThrackleSpec) {T : S.Thrackle}
    (hGt : S.numVerts T < S.numEdges T) :
    ¬ KUTConwayThrackleProp S :=
  fun hC => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt (hC T))

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_thrackle_bound_progression_verified
#print axioms linear_or_x_monotone_satisfies_conway
#print axioms xu_2017_implies_cairns_nikolayevsky_bound
#print axioms thrackle_counterexample_escapes_linear_and_monotone
#print axioms overdense_thrackle_refutes_conway

end KUT.Math400.ID279
