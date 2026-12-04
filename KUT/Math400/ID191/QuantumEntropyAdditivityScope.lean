/-
  Module      : KUT.Math400.ID191.QuantumEntropyAdditivityScope
  Version     : v2.0.0 (Cross-Domain Cluster [Quantum Information]: ID191 Minimal Dimension for Quantum Entropy Non-Additivity, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID191
  Slug        : minimal-dimension-for-quantum-entropy-non-additivity
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID191

/-- 次元 d の量子通信路族に対する最小出力フォン・ノイマンエントロピー契約仕様 -/
structure QuantumChannelEntropySpec where
  Channel : ℕ → Type
  minOutEntropy : ∀ {d : ℕ}, Channel d → ℝ
  tensorMinOutEntropy : ∀ {d : ℕ}, Channel d → Channel d → ℝ
  entropy_nonneg : ∀ {d : ℕ} (Φ : Channel d), 0 ≤ minOutEntropy Φ
  /-- 積状態入力による無条件劣加法性：S_min(Φ ⊗ Ψ) ≤ S_min(Φ) + S_min(Ψ) -/
  subadditivity : ∀ {d : ℕ} (Φ Ψ : Channel d),
    tensorMinOutEntropy Φ Ψ ≤ minOutEntropy Φ + minOutEntropy Ψ

/-- 次元 d で最小出力エントロピーの加法性破れ（Hastings 2009 型厳密不等式）が生じる述語 -/
def HasAdditivityViolation (Q : QuantumChannelEntropySpec) (d : ℕ) : Prop :=
  ∃ Φ Ψ : Q.Channel d, Q.tensorMinOutEntropy Φ Ψ < Q.minOutEntropy Φ + Q.minOutEntropy Ψ

/--
  KUT-MATH-400-ID191 検証対象命題：加法性破れが生じる最小ヒルベルト空間次元 d₀ の厳密特徴付け（Prop 定義のみ）
-/
def KUTMinimalViolationDimProp (Q : QuantumChannelEntropySpec) (d₀ : ℕ) : Prop :=
  HasAdditivityViolation Q d₀ ∧ ∀ d : ℕ, 1 ≤ d → d < d₀ → ¬ HasAdditivityViolation Q d

/-! ### 無条件・Zero-Sorry 検証定理群（加法性同値・厳密破れ非等号・最小次元一意性・qutrit下界d₀≥3・反証対偶） -/

/-- 無条件劣加法性の下で、加法等式 S_min(Φ ⊗ Ψ) = S_min(Φ) + S_min(Ψ) は逆向き不等式と同値である -/
theorem additivity_iff_ge_sum (Q : QuantumChannelEntropySpec) {d : ℕ} (Φ Ψ : Q.Channel d) :
    Q.tensorMinOutEntropy Φ Ψ = Q.minOutEntropy Φ + Q.minOutEntropy Ψ ↔
      Q.minOutEntropy Φ + Q.minOutEntropy Ψ ≤ Q.tensorMinOutEntropy Φ Ψ := by
  have hSub := Q.subadditivity Φ Ψ
  constructor
  · intro hEq; linarith
  · intro hGe; linarith

/-- 厳密な加法性破れが生じるチャネル対では、テンソル積の最小出力エントロピーは和と厳密に異なる -/
theorem strict_violation_implies_ne_sum (Q : QuantumChannelEntropySpec) {d : ℕ}
    {Φ Ψ : Q.Channel d}
    (hViol : Q.tensorMinOutEntropy Φ Ψ < Q.minOutEntropy Φ + Q.minOutEntropy Ψ) :
    Q.tensorMinOutEntropy Φ Ψ ≠ Q.minOutEntropy Φ + Q.minOutEntropy Ψ :=
  ne_of_lt hViol

/-- 最小破れ次元 d₀（d₀ ≥ 1）が存在すれば、それは一意に定まる -/
theorem minimal_violation_dim_unique (Q : QuantumChannelEntropySpec) {d₁ d₂ : ℕ}
    (hd1 : 1 ≤ d₁) (hd2 : 1 ≤ d₂)
    (hM1 : KUTMinimalViolationDimProp Q d₁) (hM2 : KUTMinimalViolationDimProp Q d₂) :
    d₁ = d₂ := by
  by_contra hne
  have hlt_or : d₁ < d₂ ∨ d₂ < d₁ := by omega
  rcases hlt_or with h12 | h21
  · exact hM2.2 d₁ hd1 h12 hM1.1
  · exact hM1.2 d₂ hd2 h21 hM2.1

/-- d = 1（自明）および d = 2（量子ビット加法性領域）で破れが存在しないなら、最小次元は d₀ ≥ 3（qutrit 以上） -/
theorem no_qubit_violation_forces_min_dim_ge_three (Q : QuantumChannelEntropySpec) {d₀ : ℕ}
    (hNo1 : ¬ HasAdditivityViolation Q 1) (hNo2 : ¬ HasAdditivityViolation Q 2)
    (hd0 : 1 ≤ d₀) (hMin : KUTMinimalViolationDimProp Q d₀) :
    3 ≤ d₀ := by
  by_contra hlt
  have hcases : d₀ = 1 ∨ d₀ = 2 := by omega
  rcases hcases with rfl | rfl
  · exact hNo1 hMin.1
  · exact hNo2 hMin.1

/-- 反証対偶：より小さい次元 d ∈ [1, d₀) で加法性破れが構成されれば d₀ は最小次元ではない -/
theorem smaller_dim_violation_refutes_minimal_dim (Q : QuantumChannelEntropySpec) {d d₀ : ℕ}
    (hd : 1 ≤ d) (hlt : d < d₀) (hViol : HasAdditivityViolation Q d) :
    ¬ KUTMinimalViolationDimProp Q d₀ := by
  intro hMin
  exact hMin.2 d hd hlt hViol

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms additivity_iff_ge_sum
#print axioms strict_violation_implies_ne_sum
#print axioms minimal_violation_dim_unique
#print axioms no_qubit_violation_forces_min_dim_ge_three
#print axioms smaller_dim_violation_refutes_minimal_dim

end KUT.Math400.ID191
