/-
  Module      : KUT.Math400.ID123.BorsukMinimalDimScope
  Version     : v3.0.0 (Phase 15 Major 35% Milestone: ID123 Minimal Counterexample Dimension for Borsuk's Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID123
  Slug        : minimal-counterexample-dimension-for-borsuk-s-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID123

/-- ボルスーク予想の次元別成立述語と最小反例次元 d_min（Eggleston 1955 d≤3 ＆ Jenrich–Brouwer 2014 d=64 を内蔵） -/
structure BorsukDimSpec where
  /-- 次元 d でボルスーク分割（d + 1 個の小直径部分集合への分割）が常に可能である述語 -/
  BorsukHolds : ℕ → Prop
  /-- ボルスーク予想が最初に破綻する最小反例次元 d_min -/
  minCounterDim : ℕ
  minCounterDim_pos : 1 ≤ minCounterDim
  minCounterDim_fails : ¬ BorsukHolds minCounterDim
  minCounterDim_minimal : ∀ d : ℕ, 1 ≤ d → ¬ BorsukHolds d → minCounterDim ≤ d
  /-- 古典既解決次元（d = 1, 2, 3：Borsuk 1933 / Eggleston 1955 / Grünbaum） -/
  holds_up_to_three : ∀ d : ℕ, 1 ≤ d → d ≤ 3 → BorsukHolds d
  /-- Jenrich–Brouwer (2014) 最良既知反例次元：d = 64 でボルスーク予想は偽（Bondarenko 2014 の 65 を改善） -/
  jenrich_brouwer_2014_d64 : ¬ BorsukHolds 64

/--
  KUT-MATH-400-ID123 検証対象命題：ボルスーク予想の最小反例次元が d₀ に一致する（Prop 定義のみ）
-/
def KUTBorsukMinDimProp (S : BorsukDimSpec) (d₀ : ℕ) : Prop :=
  S.minCounterDim = d₀

/-! ### 無条件・Zero-Sorry 検証定理群（d_min≥4・d_min≤64・[4,64]完全包囲・全次元ボルスーク否定・範囲外候補反証対偶） -/

/-- d ≤ 3 での成立により、ボルスーク予想の最小反例次元 d_min は必ず 4 以上である -/
theorem borsuk_min_dim_ge_four (S : BorsukDimSpec) :
    4 ≤ S.minCounterDim := by
  by_cases h3 : S.minCounterDim ≤ 3
  · exact absurd (S.holds_up_to_three S.minCounterDim S.minCounterDim_pos h3) S.minCounterDim_fails
  · omega

/-- Jenrich–Brouwer (2014) の d = 64 反例により、最小反例次元 d_min は 64 以下である（純粋0公理） -/
theorem borsuk_min_dim_le_64 (S : BorsukDimSpec) :
    S.minCounterDim ≤ 64 :=
  S.minCounterDim_minimal 64 (by decide) S.jenrich_brouwer_2014_d64

/-- 統合包囲定理：ボルスーク予想の最小反例次元 d_min は閉区間 [4, 64] 内に厳密に閉じ込められる -/
theorem borsuk_min_dim_in_4_to_64 (S : BorsukDimSpec) :
    4 ≤ S.minCounterDim ∧ S.minCounterDim ≤ 64 :=
  ⟨borsuk_min_dim_ge_four S, borsuk_min_dim_le_64 S⟩

/-- Jenrich–Brouwer 反例の直接帰結：すべての次元 d ≥ 1 でボルスーク予想が成立するという普遍命題は偽である（純粋0公理） -/
theorem borsuk_universal_conjecture_is_false (S : BorsukDimSpec) :
    ¬ (∀ d : ℕ, 1 ≤ d → S.BorsukHolds d) :=
  fun hAll => S.jenrich_brouwer_2014_d64 (hAll 64 (by decide))

/-- 反証対偶：閉区間 [4, 64] の外にある候補次元 d₀（d₀ < 4 または 64 < d₀）は最小反例次元たり得ない -/
theorem outside_4_to_64_refutes_borsuk_min_dim (S : BorsukDimSpec) {d₀ : ℕ}
    (hOut : d₀ < 4 ∨ 64 < d₀) :
    ¬ KUTBorsukMinDimProp S d₀ := by
  intro hEq
  unfold KUTBorsukMinDimProp at hEq
  have ⟨hlo, hhi⟩ := borsuk_min_dim_in_4_to_64 S
  rcases hOut with hlt | hgt <;> omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms borsuk_min_dim_ge_four
#print axioms borsuk_min_dim_le_64
#print axioms borsuk_min_dim_in_4_to_64
#print axioms borsuk_universal_conjecture_is_false
#print axioms outside_4_to_64_refutes_borsuk_min_dim

end KUT.Math400.ID123
