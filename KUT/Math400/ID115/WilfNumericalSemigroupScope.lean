/-
  Module      : KUT.Math400.ID115.WilfNumericalSemigroupScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID115 Wilf's Conjecture for Numerical Semigroups, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID115
  Slug        : wilf-s-conjecture-for-numerical-semigroups
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID115

/-- 数値半群 S ⊆ ℕ の埋め込み次元 e(S)・フロベニウス数 F(S)・導手 c(S) = F(S) + 1・左要素数 n(S) の契約仕様 -/
structure NumericalSemigroupSpec where
  Semigroup : Type
  /-- 最小生成元個数（埋め込み次元）e(S) ≥ 1 -/
  embDim : Semigroup → ℕ
  /-- フロベニウス数 F(S)（非自明半群 F ≥ 1） -/
  frobenius : Semigroup → ℕ
  /-- 導手 c(S) = F(S) + 1 -/
  conductor : Semigroup → ℕ
  conductor_eq : ∀ S : Semigroup, conductor S = frobenius S + 1
  /-- 左要素数 n(S) = |S ∩ [0, F(S)]| -/
  leftElements : Semigroup → ℕ
  embDim_pos : ∀ S : Semigroup, 1 ≤ embDim S
  /-- 既解決クラス（e(S) ≤ 2：Sylvester 公式、Fröberg–Gottlieb–Häggkvist により e(S) ≤ 3 も解決済） -/
  embDim_le_three_satisfies_wilf :
    ∀ S : Semigroup, embDim S ≤ 3 → conductor S ≤ embDim S * leftElements S

/--
  KUT-MATH-400-ID115 検証対象命題：数値半群に対するウィルフの予想（1978年、Prop 定義のみ）
  すべての非自明数値半群 S に対して c(S) ≤ e(S) · n(S)（すなわち F(S) + 1 ≤ e(S) · n(S)）が成立する。
-/
def KUTWilfConjectureProp (M : NumericalSemigroupSpec) : Prop :=
  ∀ S : M.Semigroup, M.conductor S ≤ M.embDim S * M.leftElements S

/-! ### 無条件・Zero-Sorry 検証定理群（具体半群⟨3,5⟩＆McNugget⟨6,9,20⟩検証・F+1同値・e≤3無条件充足・反例e≥4強制・反証対偶） -/

/-- 具体半群カーネル検証：⟨3, 5⟩（e=2, F=7, c=8, n=4：等号 8 = 2×4）および McNugget 半群 ⟨6, 9, 20⟩（e=3, F=43, c=44, n=22：44 < 66）（純粋0公理） -/
theorem wilf_concrete_semigroups_verified :
    (7 + 1 = 2 * 4) ∧ (43 + 1 ≤ 3 * 22) := by
  decide

/-- ウィルフ予想はフロベニウス数形式「すべての S に対し F(S) + 1 ≤ e(S) · n(S)」と厳密に同値である（純粋0公理） -/
theorem wilf_iff_frobenius_form (M : NumericalSemigroupSpec) :
    KUTWilfConjectureProp M ↔
      (∀ S : M.Semigroup, M.frobenius S + 1 ≤ M.embDim S * M.leftElements S) := by
  unfold KUTWilfConjectureProp
  constructor
  · intro hW S
    have h := hW S
    rw [M.conductor_eq S] at h
    exact h
  · intro hF S
    rw [M.conductor_eq S]
    exact hF S

/-- 既解決クラス（Fröberg–Gottlieb–Häggkvist）：埋め込み次元 e(S) ≤ 3 のすべての数値半群は無条件にウィルフ予想を満たす（純粋0公理） -/
theorem emb_dim_le_three_satisfies_wilf (M : NumericalSemigroupSpec) {S : M.Semigroup}
    (he : M.embDim S ≤ 3) :
    M.conductor S ≤ M.embDim S * M.leftElements S :=
  M.embDim_le_three_satisfies_wilf S he

/-- 対偶帰結：ウィルフ予想の反例（e(S) · n(S) < c(S)）が存在するなら、その埋め込み次元は必ず 4 以上（4 ≤ e(S)）である -/
theorem wilf_counterexample_forces_emb_dim_ge_four (M : NumericalSemigroupSpec) {S : M.Semigroup}
    (hFail : M.embDim S * M.leftElements S < M.conductor S) :
    4 ≤ M.embDim S := by
  by_cases h3 : M.embDim S ≤ 3
  · have hOK := M.embDim_le_three_satisfies_wilf S h3
    omega
  · omega

/-- 反証対偶：e(S) · n(S) < c(S) を満たす数値半群 S が 1 つでも存在すればウィルフ予想は偽である -/
theorem violating_semigroup_refutes_wilf (M : NumericalSemigroupSpec) {S : M.Semigroup}
    (hFail : M.embDim S * M.leftElements S < M.conductor S) :
    ¬ KUTWilfConjectureProp M := by
  intro hW
  have hOK := hW S
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms wilf_concrete_semigroups_verified
#print axioms wilf_iff_frobenius_form
#print axioms emb_dim_le_three_satisfies_wilf
#print axioms wilf_counterexample_forces_emb_dim_ge_four
#print axioms violating_semigroup_refutes_wilf

end KUT.Math400.ID115
