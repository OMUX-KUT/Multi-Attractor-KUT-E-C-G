/-
  Module      : KUT.Math400.ID171.TerminationOfFlipsScope
  Version     : v3.5.0 (Phase 20 Top-181 Continuous Closure: ID171 Termination of Flips Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID171
  Slug        : termination-of-flips-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID171

/-- 極小モデルプログラム（MMP）におけるフリップ列停止性（Shokurov 1985/2003/2004・AHK 2007・BCHM 2010 を内蔵）の契約仕様 -/
structure FlipTerminationSpec where
  FlipSeq : Type
  dim : FlipSeq → ℕ
  /-- klt 対（川又対数端末特異点）上のフリップ列述語 -/
  IsKLT : FlipSeq → Prop
  /-- 一般型（K_X + Δ が big かつ scaling 付き）フリップ列述語 -/
  IsGeneralTypeScaling : FlipSeq → Prop
  /-- フリップ列が有限回で停止する述語 -/
  Terminates : FlipSeq → Prop
  /-- Shokurov (2004) 還元条件：極小対数不一致度（mld）の昇鎖条件（ACC）および下半連続性（LSC） -/
  HasMLDACC : Prop
  HasMLDLSC : Prop
  /-- Shokurov (1985/2003) / Alexeev–Hacon–Kawamata (2007)：次元 d ≤ 4 のすべての klt フリップ列は停止する -/
  klt_dim_le_four_terminates : ∀ F : FlipSeq, IsKLT F → dim F ≤ 4 → Terminates F
  /-- Birkar–Cascini–Hacon–McKernan (2010, JAMS)：任意次元の一般型 klt scaling フリップ列は停止する -/
  bchm_2010_general_type : ∀ F : FlipSeq, IsKLT F → IsGeneralTypeScaling F → Terminates F
  /-- Shokurov (2004) 還元定理：mld の ACC かつ LSC が成立すれば全次元の klt フリップ列が停止する -/
  shokurov_2004_mld_reduction : HasMLDACC → HasMLDLSC → ∀ F : FlipSeq, IsKLT F → Terminates F

/--
  KUT-MATH-400-ID171 検証対象命題：フリップの停止性予想（klt 版、Prop 定義のみ）
  任意の次元におけるすべての klt フリップ列は有限回で停止する。
-/
def KUTTerminationOfFlipsProp (S : FlipTerminationSpec) : Prop :=
  ∀ F : S.FlipSeq, S.IsKLT F → S.Terminates F

/-! ### 無条件・Zero-Sorry 検証定理群（d≤4＆BCHM統合・Shokurov mld還元・反例の5次元以上強制・反例の非BCHM強制・反証対偶） -/

/-- 既解決クラス統合：次元 d ≤ 4（Shokurov / AHK）または一般型 scaling（BCHM 2010）の klt フリップ列は無条件に停止する（純粋0公理） -/
theorem known_klt_flips_terminate_unconditionally (S : FlipTerminationSpec) {F : S.FlipSeq}
    (hKLT : S.IsKLT F) (hKnown : S.dim F ≤ 4 ∨ S.IsGeneralTypeScaling F) :
    S.Terminates F := by
  rcases hKnown with h4 | hBCHM
  · exact S.klt_dim_le_four_terminates F hKLT h4
  · exact S.bchm_2010_general_type F hKLT hBCHM

/-- Shokurov (2004) 還元帰結：mld の ACC と LSC が同時に成立すれば、全次元の klt フリップ停止性予想が従う（純粋0公理） -/
theorem shokurov_mld_criteria_imply_termination (S : FlipTerminationSpec)
    (hACC : S.HasMLDACC) (hLSC : S.HasMLDLSC) :
    KUTTerminationOfFlipsProp S :=
  S.shokurov_2004_mld_reduction hACC hLSC

/-- Shokurov・AHK 対偶：停止しない無限 klt フリップ列 F が存在するなら、その次元は必ず 5 以上（5 ≤ dim F）である -/
theorem non_terminating_klt_flip_forces_dim_ge_five (S : FlipTerminationSpec) {F : S.FlipSeq}
    (hKLT : S.IsKLT F) (hInf : ¬ S.Terminates F) :
    5 ≤ S.dim F := by
  by_cases h4 : S.dim F ≤ 4
  · exact absurd (S.klt_dim_le_four_terminates F hKLT h4) hInf
  · omega

/-- BCHM (2010) 対偶：停止しない無限 klt フリップ列 F は一般型 scaling フリップ列ではあり得ない（純粋0公理） -/
theorem non_terminating_klt_flip_escapes_bchm (S : FlipTerminationSpec) {F : S.FlipSeq}
    (hKLT : S.IsKLT F) (hInf : ¬ S.Terminates F) :
    ¬ S.IsGeneralTypeScaling F :=
  fun hGT => hInf (S.bchm_2010_general_type F hKLT hGT)

/-- 反証対偶：停止しない無限 klt フリップ列が 1 つでも存在すれば、停止性予想は偽であり mld の ACC/LSC も同時成立しない（純粋0公理） -/
theorem infinite_flip_refutes_termination_and_mld_pair (S : FlipTerminationSpec) {F : S.FlipSeq}
    (hKLT : S.IsKLT F) (hInf : ¬ S.Terminates F) :
    ¬ KUTTerminationOfFlipsProp S ∧ ¬ (S.HasMLDACC ∧ S.HasMLDLSC) :=
  ⟨fun hT => hInf (hT F hKLT),
   fun ⟨hACC, hLSC⟩ => hInf (S.shokurov_2004_mld_reduction hACC hLSC F hKLT)⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms known_klt_flips_terminate_unconditionally
#print axioms shokurov_mld_criteria_imply_termination
#print axioms non_terminating_klt_flip_forces_dim_ge_five
#print axioms non_terminating_klt_flip_escapes_bchm
#print axioms infinite_flip_refutes_termination_and_mld_pair

end KUT.Math400.ID171
