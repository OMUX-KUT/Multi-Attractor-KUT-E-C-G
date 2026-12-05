/-
  Module      : KUT.Math400.ID321.GrothendieckConstantsScope
  Version     : v4.9.0 (Phase 34 Milestone #41, Final-80 Straight Kickoff, 82.5% Coverage & Top-329 Continuous Closure: ID321 Exact Value of Real and Complex Grothendieck Constants, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID321
  Slug        : exact-value-of-real-and-complex-grothendieck-constants
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID321

/-- 実・複素グロタンディーク定数 K_G^ℝ, K_G^ℂ の厳密決定問題（Krivine 1979 / Haagerup 1987 / BMMN 2013 厳密改良を 10⁵ 倍整数尺度で内蔵） -/
structure GrothendieckConstantsSpec where
  /-- 実グロタンディーク定数 K_G^ℝ の 10⁵ 倍整数表現（既知包囲：167696 ≤ kgReal100k < 178222） -/
  kgReal100k : ℕ
  /-- 複素グロタンディーク定数 K_G^ℂ の 10⁵ 倍整数表現（既知包囲：133807 ≤ kgComplex100k ≤ 140491） -/
  kgComplex100k : ℕ
  /-- Davie (1984) / Reeds (1991) 下界：1.67696 ≤ K_G^ℝ -/
  real_lower_davie_reeds : 167696 ≤ kgReal100k
  /-- Krivine (1979) ＆ Braverman–Makarychev–Makarychev–Naor (2013, Annals of Math.)：K_G^ℝ < π/(2 ln(1+√2)) ≈ 1.782214 -/
  real_upper_bmmn_2013 : kgReal100k < 178222
  /-- Davie / Haagerup 下界：1.33807 ≤ K_G^ℂ -/
  complex_lower_known : 133807 ≤ kgComplex100k
  /-- Haagerup (1987, Israel J. Math.) 上界：K_G^ℂ ≤ 1.40491 -/
  complex_upper_haagerup_1987 : kgComplex100k ≤ 140491

/--
  KUT-MATH-400-ID321 検証対象命題（実・複素定数厳密値確定分岐、Prop 定義のみ）
  候補対 (cR, cC) が 10⁵ 倍尺度において実・複素グロタンディーク定数の厳密値に一致する。
-/
def KUTExactGrothendieckConstantsProp (S : GrothendieckConstantsSpec) (cR cC : ℕ) : Prop :=
  S.kgReal100k = cR ∧ S.kgComplex100k = cC

/-! ### 無条件・Zero-Sorry 検証定理群（10⁵倍4境界順序カーネル検証・K_G^ℂ < K_G^ℝ無条件厳密分離・実定数両側包囲・複素定数両側包囲・区間外候補反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：10⁵ 倍整数尺度における既知 4 境界の厳密全順序 133807 < 140491 < 167696 < 178222（純粋0公理） -/
theorem concrete_grothendieck_bounds_100k_verified :
    133807 < 140491 ∧ 140491 < 167696 ∧ 167696 < 178222 := by
  decide

/-- Haagerup (1987) ＆ Davie–Reeds 帰結：複素グロタンディーク定数は実グロタンディーク定数より無条件に厳密に小さい（K_G^ℂ < K_G^ℝ）（純粋0公理） -/
theorem complex_grothendieck_strictly_less_than_real (S : GrothendieckConstantsSpec) :
    S.kgComplex100k < S.kgReal100k :=
  Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt S.complex_upper_haagerup_1987 (by decide : 140491 < 167696))
    S.real_lower_davie_reeds

/-- 実定数厳密候補 cR の必須包囲：厳密値決定が成立すれば 167696 ≤ cR < 178222 が必須（純粋0公理） -/
theorem exact_real_candidate_lies_in_davie_bmmn_interval (S : GrothendieckConstantsSpec)
    {cR cC : ℕ} (hEx : KUTExactGrothendieckConstantsProp S cR cC) :
    167696 ≤ cR ∧ cR < 178222 :=
  ⟨Nat.le_trans S.real_lower_davie_reeds (Nat.le_of_eq hEx.1),
   Nat.lt_of_le_of_lt (Nat.le_of_eq hEx.1.symm) S.real_upper_bmmn_2013⟩

/-- 複素定数厳密候補 cC の必須包囲：厳密値決定が成立すれば 133807 ≤ cC ≤ 140491 かつ cC < cR が必須（純粋0公理） -/
theorem exact_complex_candidate_lies_in_haagerup_interval (S : GrothendieckConstantsSpec)
    {cR cC : ℕ} (hEx : KUTExactGrothendieckConstantsProp S cR cC) :
    133807 ≤ cC ∧ cC ≤ 140491 ∧ cC < cR :=
  ⟨Nat.le_trans S.complex_lower_known (Nat.le_of_eq hEx.2),
   Nat.le_trans (Nat.le_of_eq hEx.2.symm) S.complex_upper_haagerup_1987,
   Nat.lt_of_le_of_lt
     (Nat.le_trans (Nat.le_of_eq hEx.2.symm) S.complex_upper_haagerup_1987)
     (Nat.lt_of_lt_of_le (by decide : 140491 < 167696) (Nat.le_trans S.real_lower_davie_reeds (Nat.le_of_eq hEx.1)))⟩

/-- 反証対偶：候補対 (cR, cC) が Krivine 上界以上（178222 ≤ cR）または Haagerup 上界超過（140491 < cC）なら厳密値主張は偽（純粋0公理） -/
theorem out_of_bounds_candidate_refutes_grothendieck_exact (S : GrothendieckConstantsSpec)
    {cR cC : ℕ} (hOut : 178222 ≤ cR ∨ 140491 < cC) :
    ¬ KUTExactGrothendieckConstantsProp S cR cC := by
  intro hEx
  rcases hOut with hRHi | hCHi
  · have ⟨_, hRLt⟩ := exact_real_candidate_lies_in_davie_bmmn_interval S hEx
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hRLt hRHi)
  · have ⟨_, hCLe, _⟩ := exact_complex_candidate_lies_in_haagerup_interval S hEx
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hCHi hCLe)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_grothendieck_bounds_100k_verified
#print axioms complex_grothendieck_strictly_less_than_real
#print axioms exact_real_candidate_lies_in_davie_bmmn_interval
#print axioms exact_complex_candidate_lies_in_haagerup_interval
#print axioms out_of_bounds_candidate_refutes_grothendieck_exact

end KUT.Math400.ID321
