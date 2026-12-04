/-
  Module      : KUT.Math400.ID061.LeopoldtConjectureScope
  Version     : v2.5.0 (Phase 10 Continuous Cluster: ID061 Leopoldt's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID061
  Slug        : leopoldt-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID061

/-- 代数体 K のディリクレ単数階数 r₁ + r₂ - 1 と p-進単数階数（Brumer–Baker 1967 アーベル体定理を内蔵）の契約仕様 -/
structure LeopoldtUnitRankSpec where
  NumberField : Type
  IsPrimeNat : ℕ → Prop
  /-- ディリクレ単数階数 rank_ℤ O_K^× = r₁ + r₂ - 1 -/
  dirichletUnitRank : NumberField → ℕ
  /-- p-進閉包単数階数 rank_{ℤ_p} U_K -/
  pAdicUnitRank : NumberField → ℕ → ℕ
  /-- 基本不等式：p-進単数階数はディリクレ単数階数を超えない -/
  padic_le_dirichlet : ∀ (K : NumberField) (p : ℕ), IsPrimeNat p → pAdicUnitRank K p ≤ dirichletUnitRank K
  /-- ℚ 上のアーベル拡大体である述語と Brumer–Baker (1967) 定理 -/
  IsAbelianOverQ : NumberField → Prop
  brumer_baker_abelian :
    ∀ (K : NumberField) (p : ℕ), IsAbelianOverQ K → IsPrimeNat p → pAdicUnitRank K p = dirichletUnitRank K

/-- レオポルト欠陥 δ(K, p) = rank_ℤ O_K^× - rank_{ℤ_p} U_K -/
def leopoldtDefect (S : LeopoldtUnitRankSpec) (K : S.NumberField) (p : ℕ) : ℕ :=
  S.dirichletUnitRank K - S.pAdicUnitRank K p

/--
  KUT-MATH-400-ID061 検証対象命題：レオポルト予想（Prop 定義のみ。公理化しない）
  すべての代数体 K と素数 p に対して p-進単数階数はディリクレ単数階数に一致する。
-/
def KUTLeopoldtConjectureProp (S : LeopoldtUnitRankSpec) : Prop :=
  ∀ (K : S.NumberField) (p : ℕ), S.IsPrimeNat p → S.pAdicUnitRank K p = S.dirichletUnitRank K

/-! ### 無条件・Zero-Sorry 検証定理群（欠陥0同値・逆不等式同値・Brumer-Bakerアーベル無欠陥・反例非アーベル強制・反証対偶） -/

/-- レオポルト予想は「すべての代数体 K と素数 p でレオポルト欠陥 δ(K, p) = 0」と厳密に同値である -/
theorem leopoldt_iff_zero_defect (S : LeopoldtUnitRankSpec) :
    KUTLeopoldtConjectureProp S ↔
      (∀ (K : S.NumberField) (p : ℕ), S.IsPrimeNat p → leopoldtDefect S K p = 0) := by
  unfold KUTLeopoldtConjectureProp leopoldtDefect
  constructor
  · intro hL K p hp
    have hEq := hL K p hp
    omega
  · intro hDef K p hp
    have hle := S.padic_le_dirichlet K p hp
    have h0 := hDef K p hp
    omega

/-- 基本不等式の下で、レオポルト予想は下界「dirichletUnitRank K ≤ pAdicUnitRank K p」と厳密に同値である -/
theorem leopoldt_iff_dirichlet_le_padic (S : LeopoldtUnitRankSpec) :
    KUTLeopoldtConjectureProp S ↔
      (∀ (K : S.NumberField) (p : ℕ), S.IsPrimeNat p → S.dirichletUnitRank K ≤ S.pAdicUnitRank K p) := by
  unfold KUTLeopoldtConjectureProp
  constructor
  · intro hL K p hp
    have hEq := hL K p hp
    omega
  · intro hGe K p hp
    have hle := S.padic_le_dirichlet K p hp
    have hge := hGe K p hp
    omega

/-- Brumer–Baker (1967) の帰結：ℚ 上のすべてのアーベル体 K と素数 p に対しレオポルト欠陥は無条件に 0 である -/
theorem brumer_baker_gives_zero_defect_for_abelian (S : LeopoldtUnitRankSpec)
    {K : S.NumberField} {p : ℕ} (hAb : S.IsAbelianOverQ K) (hp : S.IsPrimeNat p) :
    leopoldtDefect S K p = 0 := by
  unfold leopoldtDefect
  have hEq := S.brumer_baker_abelian K p hAb hp
  omega

/-- Brumer–Baker 対偶：もしレオポルト予想の反例（pAdicUnitRank < dirichletUnitRank）が存在するなら、その体 K は非アーベル体である -/
theorem leopoldt_counterexample_must_be_nonabelian (S : LeopoldtUnitRankSpec)
    {K : S.NumberField} {p : ℕ} (hp : S.IsPrimeNat p)
    (hLt : S.pAdicUnitRank K p < S.dirichletUnitRank K) :
    ¬ S.IsAbelianOverQ K := by
  intro hAb
  have hEq := S.brumer_baker_abelian K p hAb hp
  omega

/-- 反証対偶：ある代数体 K と素数 p で正のレオポルト欠陥（0 < δ(K, p)）が生じればレオポルト予想は偽である -/
theorem positive_defect_refutes_leopoldt (S : LeopoldtUnitRankSpec)
    {K : S.NumberField} {p : ℕ} (hp : S.IsPrimeNat p) (hPos : 0 < leopoldtDefect S K p) :
    ¬ KUTLeopoldtConjectureProp S := by
  intro hL
  have h0 := (leopoldt_iff_zero_defect S).mp hL K p hp
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms leopoldt_iff_zero_defect
#print axioms leopoldt_iff_dirichlet_le_padic
#print axioms brumer_baker_gives_zero_defect_for_abelian
#print axioms leopoldt_counterexample_must_be_nonabelian
#print axioms positive_defect_refutes_leopoldt

end KUT.Math400.ID061
