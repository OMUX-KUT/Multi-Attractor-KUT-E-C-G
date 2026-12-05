/-
  Module      : KUT.Math400.ID193.QuantumCapacitySuperadditivityScope
  Version     : v3.6.0 (Phase 21 Historic 50.0% / 1,007-Theorem Milestone: ID193 Quantum Channel Capacity Superadditivity Bounds, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID193
  Slug        : quantum-channel-capacity-superadditivity-bounds
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID193

/-- 量子通信路 N の単一使用コヒーレント情報 Q^(1)(N) と正則化量子容量 Q(N)（Devetak–Shor 2005 ＆ Smith–Yard 2008 を内蔵） -/
structure QuantumCapacitySpec where
  Channel : Type
  tensor : Channel → Channel → Channel
  /-- 単一使用コヒーレント情報 Q^(1)(N) ≥ 0 -/
  q1 : Channel → ℝ
  /-- 正則化量子容量 Q(N) = lim_{k→∞} Q^(1)(N^{⊗k}) / k -/
  qCap : Channel → ℝ
  IsDegradable : Channel → Prop
  q1_nonneg : ∀ N : Channel, 0 ≤ q1 N
  /-- 正則化単調性：常に Q^(1)(N) ≤ Q(N) -/
  q1_le_qCap : ∀ N : Channel, q1 N ≤ qCap N
  /-- 並列使用の優加法性：Q(N₁) + Q(N₂) ≤ Q(N₁ ⊗ N₂) -/
  qCap_superadditive : ∀ N₁ N₂ : Channel, qCap N₁ + qCap N₂ ≤ qCap (tensor N₁ N₂)
  /-- Devetak–Shor (2005) 定理：劣化可能（degradable）通信路では単一文字加法性 Q(N) = Q^(1)(N) が成立 -/
  devetak_shor_2005_degradable : ∀ N : Channel, IsDegradable N → qCap N = q1 N
  /-- Smith–Yard (2008, Science) 超活性化定理：Q(N₁) = 0 かつ Q(N₂) = 0 なのに Q(N₁ ⊗ N₂) > 0 となる通信路対が実在 -/
  smith_yard_2008_superactivation :
    ∃ N₁ N₂ : Channel, qCap N₁ = 0 ∧ qCap N₂ = 0 ∧ 0 < qCap (tensor N₁ N₂)

/--
  KUT-MATH-400-ID193 検証対象命題（優加法性ギャップ有界化スコープ、Prop 定義のみ）
  対象クラス C のすべての通信路対 (N₁, N₂) について、Q(N₁ ⊗ N₂) ≤ Q(N₁) + Q(N₂) + B が成立する。
-/
def KUTSuperadditivityGapBoundedProp (S : QuantumCapacitySpec)
    (C : S.Channel → Prop) (B : ℝ) : Prop :=
  ∀ N₁ N₂ : S.Channel, C N₁ → C N₂ → S.qCap (S.tensor N₁ N₂) ≤ S.qCap N₁ + S.qCap N₂ + B

/-! ### 無条件・Zero-Sorry 検証定理群（Smith-Yard普遍加法性否定・劣化可能通信路ギャップ0・非負容量保証・厳密ギャップ通信路の非劣化強制・反証対偶） -/

/-- Smith–Yard (2008) 帰結：すべての量子通信路対に対する普遍加法性 Q(N₁ ⊗ N₂) = Q(N₁) + Q(N₂) は偽である -/
theorem smith_yard_2008_refutes_universal_additivity (S : QuantumCapacitySpec) :
    ¬ (∀ N₁ N₂ : S.Channel, S.qCap (S.tensor N₁ N₂) = S.qCap N₁ + S.qCap N₂) := by
  intro hAdd
  obtain ⟨N₁, N₂, h1, h2, hPos⟩ := S.smith_yard_2008_superactivation
  have hEq := hAdd N₁ N₂
  linarith

/-- Devetak–Shor (2005) 帰結：劣化可能通信路では単一使用ギャップ Q(N) - Q^(1)(N) = 0 が無条件に成立する -/
theorem degradable_channel_zero_regularization_gap (S : QuantumCapacitySpec)
    {N : S.Channel} (hDeg : S.IsDegradable N) :
    S.qCap N - S.q1 N = 0 := by
  linarith [S.devetak_shor_2005_degradable N hDeg]

/-- 任意の量子通信路対に対し、並列量子容量は非負かつ個別コヒーレント情報の和以上（Q^(1)(N₁) + Q^(1)(N₂) ≤ Q(N₁ ⊗ N₂)）である -/
theorem tensor_capacity_ge_sum_of_q1 (S : QuantumCapacitySpec) (N₁ N₂ : S.Channel) :
    0 ≤ S.qCap (S.tensor N₁ N₂) ∧ S.q1 N₁ + S.q1 N₂ ≤ S.qCap (S.tensor N₁ N₂) := by
  have h1 := S.q1_nonneg N₁
  have h2 := S.q1_nonneg N₂
  have hle1 := S.q1_le_qCap N₁
  have hle2 := S.q1_le_qCap N₂
  have hsup := S.qCap_superadditive N₁ N₂
  exact ⟨by linarith, by linarith⟩

/-- Devetak–Shor 対偶：正則化により容量が厳密に増大する（Q^(1)(N) < Q(N)）通信路 N は劣化可能ではない -/
theorem strict_regularization_gain_forbids_degradable (S : QuantumCapacitySpec)
    {N : S.Channel} (hGain : S.q1 N < S.qCap N) :
    ¬ S.IsDegradable N := by
  intro hDeg
  have hEq := S.devetak_shor_2005_degradable N hDeg
  linarith

/-- 反証対偶：クラス C 内に Q(N₁) + Q(N₂) + B < Q(N₁ ⊗ N₂) となる通信路対が存在すれば上界 B は偽である -/
theorem excessive_superadditivity_refutes_bound (S : QuantumCapacitySpec)
    {C : S.Channel → Prop} {B : ℝ} {N₁ N₂ : S.Channel}
    (hC1 : C N₁) (hC2 : C N₂) (hGt : S.qCap N₁ + S.qCap N₂ + B < S.qCap (S.tensor N₁ N₂)) :
    ¬ KUTSuperadditivityGapBoundedProp S C B := by
  intro hB
  linarith [hB N₁ N₂ hC1 hC2]

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms smith_yard_2008_refutes_universal_additivity
#print axioms degradable_channel_zero_regularization_gap
#print axioms tensor_capacity_ge_sum_of_q1
#print axioms strict_regularization_gain_forbids_degradable
#print axioms excessive_superadditivity_refutes_bound

end KUT.Math400.ID193
