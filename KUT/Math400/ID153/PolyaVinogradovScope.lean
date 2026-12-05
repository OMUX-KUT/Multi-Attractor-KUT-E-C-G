/-
  Module      : KUT.Math400.ID153.PolyaVinogradovScope
  Version     : v3.3.0 (Phase 18 Continuous ID001-ID160 Closure: ID153 Optimal Constants in Polya-Vinogradov Inequality, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID153
  Slug        : optimal-constants-in-polya-vinogradov-inequality
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID153

/-- 原始ディリクレ指標和 M(χ) の最良漸近定数 c_even, c_odd（Frolenkov–Soundararajan 2013 ＆ ID007 GRH 橋渡しを内蔵） -/
structure PolyaVinogradovSpec where
  /-- 偶原始指標に対する √q log q 前置最良定数 c_even = limsup M(χ) / (√q log q) -/
  cEven : ℝ
  /-- 奇原始指標に対する √q log q 前置最良定数 c_odd -/
  cOdd : ℝ
  cEven_nonneg : 0 ≤ cEven
  cOdd_nonneg : 0 ≤ cOdd
  /-- Frolenkov–Soundararajan (2013) 無条件上界：c_even ≤ 2/π² < 21/100 かつ c_odd ≤ 1/π < 32/100 -/
  frolenkov_sound_even : cEven < (21 : ℝ) / 100
  frolenkov_sound_odd : cOdd < (32 : ℝ) / 100
  /-- 関連問題 ID007（GRH）との橋渡し（Montgomery–Vaughan 1977：GRH ⇒ M(χ) ≪ √q log log q ⇒ c_even = c_odd = 0） -/
  GRHHolds : Prop
  montgomery_vaughan_1977 : GRHHolds → cEven = 0 ∧ cOdd = 0

/--
  KUT-MATH-400-ID153 検証対象命題（漸近消滅分岐）：ポーヤ・ヴィノグラードフ √q log q 最良定数の消滅（Prop 定義のみ）
  偶奇双方の原始指標に対し c_even = 0 かつ c_odd = 0（すなわち M(χ) = o(√q log q)）が成立する。
-/
def KUTPolyaVinogradovVanishingProp (S : PolyaVinogradovSpec) : Prop :=
  S.cEven = 0 ∧ S.cOdd = 0

/-! ### 無条件・Zero-Sorry 検証定理群（ID007 GRH橋渡し・無条件[0, 0.32)包囲・古典1/2厳密改善・GRH対偶・正定数下界反証対偶） -/

/-- 古典的橋渡し（ID007 ⇒ ID153）：一般化リーマン予想（GRH）が成立すれば、√q log q 最良定数は偶奇とも厳密に 0 である（純粋0公理） -/
theorem grh_implies_pv_log_constants_vanish (S : PolyaVinogradovSpec)
    (hGRH : S.GRHHolds) :
    KUTPolyaVinogradovVanishingProp S :=
  S.montgomery_vaughan_1977 hGRH

/-- Frolenkov–Soundararajan (2013) 包囲：偶指標定数は [0, 0.21)、奇指標定数は [0, 0.32) に無条件に収まる（純粋0公理） -/
theorem pv_constants_unconditionally_bracketed (S : PolyaVinogradovSpec) :
    (0 ≤ S.cEven ∧ S.cEven < (21 : ℝ) / 100) ∧ (0 ≤ S.cOdd ∧ S.cOdd < (32 : ℝ) / 100) :=
  ⟨⟨S.cEven_nonneg, S.frolenkov_sound_even⟩, ⟨S.cOdd_nonneg, S.frolenkov_sound_odd⟩⟩

/-- 無条件評価により、偶奇双方のポーヤ・ヴィノグラードフ最良定数は古典的余裕上界 1/2 を厳密に下回る -/
theorem pv_constants_strictly_below_half (S : PolyaVinogradovSpec) :
    S.cEven < (1 : ℝ) / 2 ∧ S.cOdd < (1 : ℝ) / 2 := by
  constructor <;> linarith [S.frolenkov_sound_even, S.frolenkov_sound_odd]

/-- GRH 対偶（¬ID153 ⇒ ¬ID007）：√q log q 定数の消滅が破綻すれば一般化リーマン予想（GRH）も偽である（純粋0公理） -/
theorem pv_nonvanishing_refutes_grh (S : PolyaVinogradovSpec)
    (hFail : ¬ KUTPolyaVinogradovVanishingProp S) :
    ¬ S.GRHHolds :=
  fun hGRH => hFail (grh_implies_pv_log_constants_vanish S hGRH)

/-- 反証対偶：c_even > 0 または c_odd > 0 の正値下界が示されれば √q log q 定数消滅命題は偽である -/
theorem positive_pv_constant_refutes_vanishing (S : PolyaVinogradovSpec)
    (hPos : 0 < S.cEven ∨ 0 < S.cOdd) :
    ¬ KUTPolyaVinogradovVanishingProp S := by
  intro ⟨hE, hO⟩
  rcases hPos with h1 | h2 <;> linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms grh_implies_pv_log_constants_vanish
#print axioms pv_constants_unconditionally_bracketed
#print axioms pv_constants_strictly_below_half
#print axioms pv_nonvanishing_refutes_grh
#print axioms positive_pv_constant_refutes_vanishing

end KUT.Math400.ID153
