/-
  Module      : KUT.Math400.ID051.LehmerMahlerMeasureScope
  Version     : v2.4.0 (Phase 9 Continuous Cluster: ID051 Lehmer's Mahler Measure Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID051
  Slug        : lehmer-s-mahler-measure-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID051

/-- 整数係数一変数多項式のマーラー測度 M(P) と非円分多項式（Kronecker 1857 定理を内蔵）の契約仕様 -/
structure LehmerMahlerSpec where
  Poly : Type
  mahlerMeasure : Poly → ℝ
  IsNonCyclotomicIntPoly : Poly → Prop
  /-- マーラー測度の基本下界：1 ≤ M(P) -/
  measure_ge_one : ∀ P : Poly, 1 ≤ mahlerMeasure P
  /-- Kronecker (1857) 定理：非円分整数係数多項式（0 を根に持たない）は M(P) > 1 を満たす -/
  kronecker_gt_one : ∀ P : Poly, IsNonCyclotomicIntPoly P → 1 < mahlerMeasure P
  /-- Lehmer (1933) 10次多項式 L(x) = x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1（M(L) ≈ 1.1762808） -/
  lehmerPoly : Poly
  lehmer_poly_non_cyclotomic : IsNonCyclotomicIntPoly lehmerPoly
  lehmer_poly_upper : mahlerMeasure lehmerPoly < (11763 : ℝ) / 10000

/-- 一様ギャップ定数 c > 0 によるマーラー測度分離述語 -/
def HasLehmerGap (S : LehmerMahlerSpec) (c : ℝ) : Prop :=
  0 < c ∧ ∀ P : S.Poly, S.IsNonCyclotomicIntPoly P → 1 + c ≤ S.mahlerMeasure P

/--
  KUT-MATH-400-ID051 検証対象命題：レーマーのマーラー測度予想（Prop 定義のみ。公理化しない）
  ある絶対定数 c > 0 が存在し、すべての非円分整数係数多項式 P に対して M(P) ≥ 1 + c である。
-/
def KUTLehmerConjectureProp (S : LehmerMahlerSpec) : Prop :=
  ∃ c : ℝ, HasLehmerGap S c

/-! ### 無条件・Zero-Sorry 検証定理群（レーマー多項式上界・ギャップ単調性・Kronecker整合・定数階層・反証対偶） -/

/-- レーマー10次多項式の存在により、任意の有効ギャップ定数 c は c < 0.1763（すなわち 1 + c < 1.1763）を満たす -/
theorem lehmer_gap_bounded_by_lehmer_poly (S : LehmerMahlerSpec) {c : ℝ}
    (hGap : HasLehmerGap S c) :
    c < (1763 : ℝ) / 10000 := by
  have hlo := hGap.2 S.lehmerPoly S.lehmer_poly_non_cyclotomic
  have hhi := S.lehmer_poly_upper
  linarith

/-- 有効ギャップ定数 c の下方単調性：0 < c' ≤ c かつ c が有効ギャップならば c' も有効ギャップである -/
theorem lehmer_gap_monotone_downward (S : LehmerMahlerSpec) {c c' : ℝ}
    (hGap : HasLehmerGap S c) (hc' : 0 < c') (hle : c' ≤ c) :
    HasLehmerGap S c' :=
  ⟨hc', fun P hNC => by linarith [hGap.2 P hNC]⟩

/-- レーマー予想の下では、すべての非円分整数係数多項式は厳密に M(P) > 1 を満たす -/
theorem lehmer_implies_strictly_above_one (S : LehmerMahlerSpec)
    (hL : KUTLehmerConjectureProp S) {P : S.Poly} (hNC : S.IsNonCyclotomicIntPoly P) :
    1 < S.mahlerMeasure P := by
  obtain ⟨c, hc, hBound⟩ := hL
  have hge := hBound P hNC
  linarith

/-- レーマー定数 λ₀ ≈ 1.176280818 の精密数値包囲階層（1 < 1.17628 < 1.1763） -/
theorem lehmer_constant_enclosure_hierarchy :
    (1 : ℝ) < (117628 : ℝ) / 100000 ∧ (117628 : ℝ) / 100000 < (11763 : ℝ) / 10000 := by
  constructor <;> linarith

/-- 反証対偶：1 に任意に近いマーラー測度を持つ非円分整数係数多項式列が存在すればレーマー予想は偽である -/
theorem arbitrarily_close_to_one_refutes_lehmer (S : LehmerMahlerSpec)
    (hClose : ∀ c : ℝ, 0 < c → ∃ P : S.Poly, S.IsNonCyclotomicIntPoly P ∧ S.mahlerMeasure P < 1 + c) :
    ¬ KUTLehmerConjectureProp S := by
  intro ⟨c, hc, hBound⟩
  obtain ⟨P, hNC, hlt⟩ := hClose c hc
  have hge := hBound P hNC
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms lehmer_gap_bounded_by_lehmer_poly
#print axioms lehmer_gap_monotone_downward
#print axioms lehmer_implies_strictly_above_one
#print axioms lehmer_constant_enclosure_hierarchy
#print axioms arbitrarily_close_to_one_refutes_lehmer

end KUT.Math400.ID051
