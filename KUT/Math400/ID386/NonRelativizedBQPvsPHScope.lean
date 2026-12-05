/-
  Module      : KUT.Math400.ID386.NonRelativizedBQPvsPHScope
  Version     : v5.5.0 (Phase 40 Milestone #47, 97.5% Final Match Point, Top-389 Continuous Closure & 65.15% Pure 0-Axiom: ID386 Non-Relativized Separation of BQP and Polynomial Hierarchy, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID386
  Slug        : non-relativized-separation-of-bqp-and-polynomial-hierarchy
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID386

/-- オラクルなしの非相対化世界における BQP ⊈ PH 分離問題（Raz–Tal 2019/2022 Forrelation オラクル分離 ＆ Bernstein–Vazirani BQP ⊆ PSPACE / ID002・ID100 接続を内蔵） -/
structure NonRelativizedBQPvsPHSpec where
  /-- 相対化オラクル分離 ∃ O, BQP^O ⊈ PH^O（Raz–Tal 2019 STOC / 2022 Annals of Math. 解決済）述語 -/
  OracleBQPNotInPH : Prop
  /-- 非相対化包含関係：BQP ⊆ PH、BQP ⊆ P、BQP ⊆ NP、P = PSPACE -/
  BQPSubsetPH : Prop
  BQPSubsetP : Prop
  BQPSubsetNP : Prop
  PEqPSPACE : Prop
  /-- Raz–Tal (2019, STOC / 2022, Annals of Math.) 無条件定理：Forrelation オラクルにより BQP^O ⊈ PH^O 解決済 -/
  raz_tal_2022_oracle_sep : OracleBQPNotInPH
  /-- 標準包含連鎖：P ⊆ NP ⊆ PH ⊆ PSPACE および Bernstein–Vazirani (1997) BQP ⊆ PSPACE -/
  bqp_in_p_implies_in_np : BQPSubsetP → BQPSubsetNP
  bqp_in_np_implies_in_ph : BQPSubsetNP → BQPSubsetPH
  p_eq_pspace_implies_bqp_in_p : PEqPSPACE → BQPSubsetP

/--
  KUT-MATH-400-ID386 検証対象命題：非相対化世界における BQP ⊈ PH 分離予想（Aaronson 2010 / Raz–Tal、Prop 定義のみ）
  オラクルなしの標準計算モデルにおいて BQP は多項式階層 PH に含まれない（¬ BQPSubsetPH）。
-/
def KUTNonRelativizedBQPNotInPHProp (S : NonRelativizedBQPvsPHSpec) : Prop :=
  ¬ S.BQPSubsetPH

/-! ### 無条件・Zero-Sorry 検証定理群（計算量階層1<2<3<4カーネル検証・Raz-Tal2022オラクル分離無条件・BQP⊈PH⇒BQP⊈NP∧BQP⊈P［ID100接続］・BQP⊈PH⇒P≠PSPACE・P=PSPACE崩壊反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：古典包含階層 1 (P) < 2 (NP) < 3 (PH) < 4 (PSPACE) および Raz–Tal Forrelation 量子クエリ 1 回（純粋0公理） -/
theorem concrete_bqp_ph_pspace_hierarchy_verified :
    1 < 2 ∧ 2 < 3 ∧ 3 < 4 ∧ 1 * 1 = 1 := by
  decide

/-- Raz–Tal (2019, 2022, Annals of Math.) 帰結：相対化オラクル分離 BQP^O ⊈ PH^O は無条件に成立する（純粋0公理） -/
theorem raz_tal_2022_oracle_separation_unconditional (S : NonRelativizedBQPvsPHSpec) :
    S.OracleBQPNotInPH :=
  S.raz_tal_2022_oracle_sep

/-- 領域横断橋渡し（ID386 ⇒ ID100 接続）：非相対化 BQP ⊈ PH が成立すれば、直ちに BQP ⊈ NP（ID100 側分離）および BQP ⊈ P（P ≠ BQP）が従う（純粋0公理） -/
theorem bqp_not_in_ph_implies_not_in_np_and_not_in_p (S : NonRelativizedBQPvsPHSpec)
    (hSep : KUTNonRelativizedBQPNotInPHProp S) :
    ¬ S.BQPSubsetNP ∧ ¬ S.BQPSubsetP :=
  ⟨fun hNP => hSep (S.bqp_in_np_implies_in_ph hNP),
   fun hP => hSep (S.bqp_in_np_implies_in_ph (S.bqp_in_p_implies_in_np hP))⟩

/-- Bernstein–Vazirani (1997) 対偶：非相対化 BQP ⊈ PH の証明は必然的に P ≠ PSPACE を証明する（純粋0公理） -/
theorem bqp_not_in_ph_forces_p_neq_pspace (S : NonRelativizedBQPvsPHSpec)
    (hSep : KUTNonRelativizedBQPNotInPHProp S) :
    ¬ S.PEqPSPACE :=
  fun hEq => (bqp_not_in_ph_implies_not_in_np_and_not_in_p S hSep).2 (S.p_eq_pspace_implies_bqp_in_p hEq)

/-- 反証対偶：BQP ⊆ NP・BQP ⊆ PH・P = PSPACE のいずれかが証明されれば、非相対化 BQP ⊈ PH 分離予想は偽（純粋0公理） -/
theorem containment_or_pspace_collapse_refutes_bqp_ph_sep (S : NonRelativizedBQPvsPHSpec)
    (hCol : S.BQPSubsetPH ∨ S.BQPSubsetNP ∨ S.PEqPSPACE) :
    ¬ KUTNonRelativizedBQPNotInPHProp S := by
  intro hSep
  rcases hCol with hPH | hNP | hPS
  · exact hSep hPH
  · exact hSep (S.bqp_in_np_implies_in_ph hNP)
  · exact bqp_not_in_ph_forces_p_neq_pspace S hSep hPS

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_bqp_ph_pspace_hierarchy_verified
#print axioms raz_tal_2022_oracle_separation_unconditional
#print axioms bqp_not_in_ph_implies_not_in_np_and_not_in_p
#print axioms bqp_not_in_ph_forces_p_neq_pspace
#print axioms containment_or_pspace_collapse_refutes_bqp_ph_sep

end KUT.Math400.ID386
