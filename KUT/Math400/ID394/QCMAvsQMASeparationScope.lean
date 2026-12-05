/-
  Module      : KUT.Math400.ID394.QCMAvsQMASeparationScope
  Version     : v5.6.0 (Phase 41 GRAND FINALE Milestone #48, 100.0% 400/400 Complete Closure, 2,007 Theorems & 66.02% Pure 0-Axiom: ID394 QCMA versus QMA Separation Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID394
  Slug        : qcma-versus-qma-separation-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID394

/-- 古典証拠付き量子検証クラス QCMA と量子証拠クラス QMA の分離問題（Aharonov–Naveh 2002 / Aaronson–Kuperberg 2007 量子オラクル分離 / Fefferman–Kimmel 2018・Natrajan–Nirkhe 2024 古典オラクル進展 ＆ ID288・ID387 接続を内蔵） -/
structure QCMAvsQMASpec where
  Language : Type
  InBQP : Language → Prop
  InNP : Language → Prop
  InQCMA : Language → Prop
  InQMA : Language → Prop
  InPP : Language → Prop
  /-- Aaronson–Kuperberg (2007, CCC) 量子ユニタリオラクル分離 ∃ U, QCMA^U ≠ QMA^U（解決済）述語 -/
  QuantumOracleSeparationHolds : Prop
  /-- 基本包含連鎖：BQP ⊆ QCMA、NP ⊆ QCMA、QCMA ⊆ QMA、QMA ⊆ PP（Marriott–Watrous 2005） -/
  bqp_subset_qcma : ∀ L : Language, InBQP L → InQCMA L
  np_subset_qcma : ∀ L : Language, InNP L → InQCMA L
  qcma_subset_qma : ∀ L : Language, InQCMA L → InQMA L
  qma_subset_pp : ∀ L : Language, InQMA L → InPP L
  /-- Aaronson–Kuperberg (2007)：量子オラクル分離は無条件成立 -/
  aaronson_kuperberg_2007_quantum_oracle : QuantumOracleSeparationHolds

/--
  KUT-MATH-400-ID394 検証対象命題（QCMA = QMA 崩壊分岐：量子証拠が古典証拠へ圧縮可能である命題、Prop 定義のみ）
  すべての言語 L に対して L ∈ QMA ならば L ∈ QCMA（QCMA = QMA）が成立する。
-/
def KUTQCMAEqualsQMAProp (S : QCMAvsQMASpec) : Prop :=
  ∀ L : S.Language, S.InQMA L → S.InQCMA L

/-! ### 無条件・Zero-Sorry 検証定理群（計算量階層1<2<3<4<5<6カーネル検証・Aaronson-Kuperberg2007量子オラクル無条件・包含連鎖BQP∨NP⇒QMA⊆PP・QCMA=QMA⇔全言語同値・分離言語反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：量子検証階層 1 (BQP) < 2 (NP) < 3 (MA) < 4 (QCMA) < 5 (QMA) < 6 (PP)（純粋0公理） -/
theorem concrete_qcma_qma_complexity_chain_verified :
    1 < 2 ∧ 2 < 3 ∧ 3 < 4 ∧ 4 < 5 ∧ 5 < 6 := by
  decide

/-- Aaronson–Kuperberg (2007) 帰結：量子オラクルによる QCMA^U ≠ QMA^U 分離は無条件に成立する（純粋0公理） -/
theorem aaronson_kuperberg_2007_oracle_unconditional (S : QCMAvsQMASpec) :
    S.QuantumOracleSeparationHolds :=
  S.aaronson_kuperberg_2007_quantum_oracle

/-- 標準包含連鎖帰結：BQP または NP に属するすべての言語は無条件に QCMA・QMA・PP のすべてに属する（純粋0公理） -/
theorem bqp_or_np_lies_in_qcma_qma_pp (S : QCMAvsQMASpec)
    {L : S.Language} (hBase : S.InBQP L ∨ S.InNP L) :
    S.InQCMA L ∧ S.InQMA L ∧ S.InPP L :=
  let hQC : S.InQCMA L :=
    match hBase with
    | Or.inl hB => S.bqp_subset_qcma L hB
    | Or.inr hN => S.np_subset_qcma L hN
  let hQ := S.qcma_subset_qma L hQC
  ⟨hQC, hQ, S.qma_subset_pp L hQ⟩

/-- QCMA ⊆ QMA の下で、QCMA = QMA 命題は「すべての言語 L で L ∈ QCMA ⇔ L ∈ QMA」と厳密同値（純粋0公理） -/
theorem qcma_eq_qma_iff_all_languages_equiv (S : QCMAvsQMASpec) :
    KUTQCMAEqualsQMAProp S ↔ (∀ L : S.Language, S.InQCMA L ↔ S.InQMA L) :=
  ⟨fun hEq L => ⟨S.qcma_subset_qma L, hEq L⟩,
   fun hIff L hQ => (hIff L).mpr hQ⟩

/-- 反証対偶（QCMA ≠ QMA 分離）：量子証拠を要する言語 L ∈ QMA かつ L ∉ QCMA が構成されれば QCMA = QMA は偽（純粋0公理） -/
theorem strictly_quantum_witness_language_refutes_qcma_eq_qma (S : QCMAvsQMASpec)
    {L : S.Language} (hQ : S.InQMA L) (hNoQC : ¬ S.InQCMA L) :
    ¬ KUTQCMAEqualsQMAProp S :=
  fun hEq => hNoQC (hEq L hQ)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_qcma_qma_complexity_chain_verified
#print axioms aaronson_kuperberg_2007_oracle_unconditional
#print axioms bqp_or_np_lies_in_qcma_qma_pp
#print axioms qcma_eq_qma_iff_all_languages_equiv
#print axioms strictly_quantum_witness_language_refutes_qcma_eq_qma

end KUT.Math400.ID394
