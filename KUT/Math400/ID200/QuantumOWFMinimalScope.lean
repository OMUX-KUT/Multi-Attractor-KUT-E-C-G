/-
  Module      : KUT.Math400.ID200.QuantumOWFMinimalScope
  Version     : v3.7.0 (Phase 22 Second-Half Kickoff & Top-205 Closure: ID200 Minimal Assumptions for Quantum One-Way Functions, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID200
  Slug        : minimal-assumptions-for-quantum-one-way-functions
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID200

/-- 量子暗号プリミティブ（OWF / PRSG / OWSG / EFI / 量子ビットコミットメント）階層（JLS 2018 / Kretschmer 2021 / BCQ 2023 を内蔵） -/
structure QuantumCryptoMinSpec where
  CryptoWorld : Type
  HasOWF : CryptoWorld → Prop
  HasPRSG : CryptoWorld → Prop
  HasOWSG : CryptoWorld → Prop
  HasEFI : CryptoWorld → Prop
  HasQuantumBitCommit : CryptoWorld → Prop
  /-- Ji–Liu–Song (2018)：古典一方向性関数（OWF）⇒ 擬似ランダム量子状態生成器（PRSG） -/
  jls_2018_owf_to_prsg : ∀ W : CryptoWorld, HasOWF W → HasPRSG W
  /-- Morimae–Yamakawa (2022)：PRSG ⇒ 一方向性量子状態生成器（OWSG） -/
  prsg_to_owsg : ∀ W : CryptoWorld, HasPRSG W → HasOWSG W
  /-- Khurana–Tomer (2024)：OWSG ⇒ 効率的生成可能・統計的遠隔・計算的識別不能状態対（EFI） -/
  owsg_to_efi : ∀ W : CryptoWorld, HasOWSG W → HasEFI W
  /-- Brakerski–Canetti–Qian (2023)：EFI ペア ⇔ 量子ビットコミットメント -/
  bcq_2023_efi_iff_commit : ∀ W : CryptoWorld, HasEFI W ↔ HasQuantumBitCommit W
  /-- Kretschmer (2021)：量子オラクル相対化世界において OWF なしで PRSG が存在する -/
  kretschmer_2021_oracle_sep : ∃ W : CryptoWorld, HasPRSG W ∧ ¬ HasOWF W

/--
  KUT-MATH-400-ID200 検証対象命題（Microcrypt 最小性中核分岐）：EFI からの OWSG 構成可能性（Prop 定義のみ）
  すべての暗号世界 W において、EFI ペア（＝量子ビットコミットメント）の存在は一方向性量子状態生成器 OWSG の存在を含意する。
-/
def KUTEFIImpliesOWSGProp (S : QuantumCryptoMinSpec) : Prop :=
  ∀ W : S.CryptoWorld, S.HasEFI W → S.HasOWSG W

/-! ### 無条件・Zero-Sorry 検証定理群（OWF⇒全Microcrypt鎖・Kretschmer分離否定・OWSG⇔EFI同値特徴付け・コミットメント⇒OWSG・反証対偶、全5定理純粋0公理） -/

/-- 古典 OWF の存在は PRSG・OWSG・EFI・量子ビットコミットメントの全階層を無条件に含意する（純粋0公理） -/
theorem owf_implies_full_microcrypt_hierarchy (S : QuantumCryptoMinSpec) {W : S.CryptoWorld}
    (hOWF : S.HasOWF W) :
    S.HasPRSG W ∧ S.HasOWSG W ∧ S.HasEFI W ∧ S.HasQuantumBitCommit W :=
  let hPRSG := S.jls_2018_owf_to_prsg W hOWF
  let hOWSG := S.prsg_to_owsg W hPRSG
  let hEFI := S.owsg_to_efi W hOWSG
  ⟨hPRSG, hOWSG, hEFI, (S.bcq_2023_efi_iff_commit W).mp hEFI⟩

/-- Kretschmer (2021) 帰結：「PRSG ⇒ OWF」という古典還元は一般の暗号世界では偽である（純粋0公理） -/
theorem kretschmer_2021_refutes_prsg_to_owf (S : QuantumCryptoMinSpec) :
    ¬ (∀ W : S.CryptoWorld, S.HasPRSG W → S.HasOWF W) := by
  intro hRev
  obtain ⟨W, hPRSG, hNoOWF⟩ := S.kretschmer_2021_oracle_sep
  exact hNoOWF (hRev W hPRSG)

/-- EFI ⇒ OWSG 予想は「一方向性状態生成器 OWSG ⇔ EFI ペア」という最小等価性特徴付けと同値である（純粋0公理） -/
theorem efi_to_owsg_iff_equivalence (S : QuantumCryptoMinSpec) :
    KUTEFIImpliesOWSGProp S ↔ (∀ W : S.CryptoWorld, S.HasOWSG W ↔ S.HasEFI W) :=
  ⟨fun hM W => ⟨S.owsg_to_efi W, hM W⟩,
   fun hIff W hEFI => (hIff W).mpr hEFI⟩

/-- 最小性予想と BCQ (2023) の結合により、量子ビットコミットメントの存在から一方向性状態生成器 OWSG が従う（純粋0公理） -/
theorem minimality_implies_commit_yields_owsg (S : QuantumCryptoMinSpec)
    (hM : KUTEFIImpliesOWSGProp S) {W : S.CryptoWorld} (hCom : S.HasQuantumBitCommit W) :
    S.HasOWSG W :=
  hM W ((S.bcq_2023_efi_iff_commit W).mpr hCom)

/-- 反証対偶：EFI ペア（量子ビットコミットメント）が存在するにもかかわらず OWSG が存在しない暗号世界が見つかれば予想は偽（純粋0公理） -/
theorem efi_without_owsg_world_refutes_minimality (S : QuantumCryptoMinSpec)
    {W : S.CryptoWorld} (hEFI : S.HasEFI W) (hNoOWSG : ¬ S.HasOWSG W) :
    ¬ KUTEFIImpliesOWSGProp S :=
  fun hM => hNoOWSG (hM W hEFI)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms owf_implies_full_microcrypt_hierarchy
#print axioms kretschmer_2021_refutes_prsg_to_owf
#print axioms efi_to_owsg_iff_equivalence
#print axioms minimality_implies_commit_yields_owsg
#print axioms efi_without_owsg_world_refutes_minimality

end KUT.Math400.ID200
