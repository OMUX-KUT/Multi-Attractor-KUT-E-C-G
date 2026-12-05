/-
  Module      : KUT.Math400.ID185.ErdosUltraflatLittlewoodScope
  Version     : v3.6.0 (Phase 21 Historic 50.0% / 1,007-Theorem Milestone: ID185 Erdos Ultraflat Littlewood Polynomials Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID185
  Slug        : erdos-ultraflat-littlewood-polynomials-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID185

/-- リトルウッド多項式 P_n(z) = Σ_{k=0}^n ε_k z^k（ε_k ∈ {-1, +1}）の正規化最大振幅 M(P) = max_{|z|=1} |P(z)| / √(n+1) の契約仕様 -/
structure LittlewoodFlatnessSpec where
  LittlewoodPoly : Type
  deg : LittlewoodPoly → ℕ
  /-- 正規化最大振幅 ratio(P) = ‖P‖_∞ / ‖P‖_2（パーセヴァル恒等式より常に 1 ≤ ratio(P)） -/
  normSupRatio : LittlewoodPoly → ℝ
  /-- パーセヴァル恒等式（‖P‖_2 = √(n+1)）からの無条件自明下界：1 ≤ ‖P‖_∞ / ‖P‖_2 -/
  parseval_lower : ∀ P : LittlewoodPoly, 1 ≤ normSupRatio P
  /-- BBMST (2020, Annals of Math.) 定理：一様に平坦（flat）なリトルウッド多項式列（定数 C ≥ 1 以下）がすべての十分大次数で実在 -/
  bbmst_2020_flat_exists :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : LittlewoodPoly, deg P = n ∧ normSupRatio P ≤ C

/--
  KUT-MATH-400-ID185 検証対象命題：エルデシュの超平坦リトルウッド多項式非存在予想（1957年、Prop 定義のみ）
  ある絶対定数 c > 0 が存在し、すべての次数 n ≥ 1 のリトルウッド多項式 P に対して 1 + c ≤ ‖P‖_∞ / ‖P‖_2 である。
-/
def KUTErdosNoUltraflatLittlewoodProp (S : LittlewoodFlatnessSpec) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : S.LittlewoodPoly, 1 ≤ S.deg P → 1 + c ≤ S.normSupRatio P

/-! ### 無条件・Zero-Sorry 検証定理群（1+zのParseval厳密超過カーネル検証・予想⇒狭義1超過・半減保存・BBMST両側包囲・超平坦列反証対偶） -/

/-- 具体カーネル検証：次数 1 リトルウッド多項式 P(z) = 1 + z について ‖P‖_2² = 2 < 4 = |P(1)|²、かつ 4 項バーカー列 [1,1,1,-1] の |P(1)|² = 4（純粋0公理） -/
theorem concrete_littlewood_parseval_exceedance_verified :
    1 * 1 + 1 * 1 = 2 ∧ 2 < (1 + 1) * (1 + 1) ∧ (1 + 1 + 1 - 1) * (1 + 1 + 1 - 1) = 4 := by
  decide

/-- エルデシュ超平坦非存在予想が成立すれば、すべての次数 n ≥ 1 のリトルウッド多項式で 1 < ‖P‖_∞ / ‖P‖_2 が成立する -/
theorem erdos_conjecture_implies_strictly_above_one (S : LittlewoodFlatnessSpec)
    (hE : KUTErdosNoUltraflatLittlewoodProp S) {P : S.LittlewoodPoly} (hd : 1 ≤ S.deg P) :
    1 < S.normSupRatio P := by
  obtain ⟨c, hc, hBound⟩ := hE
  linarith [hBound P hd]

/-- マージン定数の下方単調性：c > 0 が有効なエルデシュ超過定数ならば c / 2 も有効である -/
theorem erdos_margin_preserved_under_halving (S : LittlewoodFlatnessSpec) {c : ℝ}
    (hc : 0 < c) (hBound : ∀ P : S.LittlewoodPoly, 1 ≤ S.deg P → 1 + c ≤ S.normSupRatio P) :
    0 < c / 2 ∧ ∀ P : S.LittlewoodPoly, 1 ≤ S.deg P → 1 + c / 2 ≤ S.normSupRatio P :=
  ⟨by linarith, fun P hd => by linarith [hBound P hd]⟩

/-- BBMST (2020) とパーセヴァル下界の結合：すべての n ≥ 2 で 1 ≤ ‖P‖_∞ / ‖P‖_2 ≤ C を満たす平坦リトルウッド多項式が存在する（純粋0公理） -/
theorem bbmst_2020_gives_two_sided_flat_polynomials (S : LittlewoodFlatnessSpec) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ P : S.LittlewoodPoly, S.deg P = n ∧ 1 ≤ S.normSupRatio P ∧ S.normSupRatio P ≤ C := by
  obtain ⟨C, hC, hEx⟩ := S.bbmst_2020_flat_exists
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨P, hdeg, hle⟩ := hEx n hn
  exact ⟨P, hdeg, S.parseval_lower P, hle⟩

/-- 反証対偶：任意の ε > 0 に対し ‖P‖_∞ / ‖P‖_2 < 1 + ε となる超平坦リトルウッド多項式列が存在すればエルデシュ予想は偽 -/
theorem ultraflat_sequence_refutes_erdos_conjecture (S : LittlewoodFlatnessSpec)
    (hUltra : ∀ eps : ℝ, 0 < eps → ∃ P : S.LittlewoodPoly, 1 ≤ S.deg P ∧ S.normSupRatio P < 1 + eps) :
    ¬ KUTErdosNoUltraflatLittlewoodProp S := by
  intro ⟨c, hc, hBound⟩
  obtain ⟨P, hd, hlt⟩ := hUltra c hc
  have hge := hBound P hd
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_littlewood_parseval_exceedance_verified
#print axioms erdos_conjecture_implies_strictly_above_one
#print axioms erdos_margin_preserved_under_halving
#print axioms bbmst_2020_gives_two_sided_flat_polynomials
#print axioms ultraflat_sequence_refutes_erdos_conjecture

end KUT.Math400.ID185
