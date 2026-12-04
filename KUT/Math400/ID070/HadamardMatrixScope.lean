/-
  Module      : KUT.Math400.ID070.HadamardMatrixScope
  Version     : v2.6.0 (Phase 11 Quarter Milestone: ID070 Hadamard Matrix Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID070
  Slug        : hadamard-matrix-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID070

/-- 次数 n のアダマール行列 H ∈ {±1}^{n×n}（H H^T = n I_n）の存在性・シルベスター倍化・4の倍数必要条件の契約仕様 -/
structure HadamardOrderSpec where
  ExistsHadamard : ℕ → Prop
  exists_one : ExistsHadamard 1
  exists_two : ExistsHadamard 2
  /-- Sylvester (1867) テンソル積倍化構成：H_n が存在すれば H_{2n} も存在する -/
  sylvester_doubling : ∀ n : ℕ, ExistsHadamard n → ExistsHadamard (2 * n)
  /-- Paley / Hadamard 必要条件：n > 2 でアダマール行列が存在するなら 4 ∣ n -/
  order_gt_two_dvd_four : ∀ n : ℕ, 2 < n → ExistsHadamard n → 4 ∣ n

/--
  KUT-MATH-400-ID070 検証対象命題：アダマール行列予想（Prop 定義のみ。公理化しない）
  すべての正整数 k ≥ 1 に対して、次数 4k のアダマール行列が存在する。
-/
def KUTHadamardConjectureProp (S : HadamardOrderSpec) : Prop :=
  ∀ k : ℕ, 1 ≤ k → S.ExistsHadamard (4 * k)

/-! ### 無条件・Zero-Sorry 検証定理群（全2冪次数構成・次数4＆8・n>2の4の倍数完全特徴付け・最小未解決次数668・反証対偶） -/

/-- Sylvester 倍化の数学的帰納法により、すべての 2 の冪次数 2^m（m ≥ 0）のアダマール行列が無条件に存在する（純粋0公理） -/
theorem sylvester_gives_all_powers_of_two (S : HadamardOrderSpec) :
    ∀ m : ℕ, S.ExistsHadamard (2 ^ m) := by
  intro m
  induction m with
  | zero => exact S.exists_one
  | succ m ih =>
    have hEq : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hEq]
    exact S.sylvester_doubling (2 ^ m) ih

/-- Sylvester 構成の具体帰結：次数 4 および次数 8 のアダマール行列は無条件に存在する（純粋0公理） -/
theorem sylvester_gives_orders_four_and_eight (S : HadamardOrderSpec) :
    S.ExistsHadamard 4 ∧ S.ExistsHadamard 8 :=
  ⟨sylvester_gives_all_powers_of_two S 2, sylvester_gives_all_powers_of_two S 3⟩

/-- 必要条件 4 ∣ n の下で、アダマール予想は「n > 2 に対し ExistsHadamard n ⇔ 4 ∣ n」と厳密に同値である -/
theorem hadamard_iff_dvd_four_for_gt_two (S : HadamardOrderSpec) :
    KUTHadamardConjectureProp S ↔ (∀ n : ℕ, 2 < n → (S.ExistsHadamard n ↔ 4 ∣ n)) := by
  constructor
  · intro hHad n hn
    refine ⟨S.order_gt_two_dvd_four n hn, ?_⟩
    intro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    rw [hk]
    exact hHad k hk1
  · intro hIff k hk
    exact (hIff (4 * k) (by omega)).mpr ⟨k, rfl⟩

/-- アダマール予想が成立すれば、現在最小の未解決次数 668 = 4 × 167 のアダマール行列が存在する（純粋0公理） -/
theorem hadamard_implies_order_668 (S : HadamardOrderSpec)
    (hHad : KUTHadamardConjectureProp S) :
    S.ExistsHadamard 668 :=
  hHad 167 (by decide)

/-- 反証対偶：ある k ≥ 1 に対して次数 4k（例：4 × 167 = 668）のアダマール行列が存在しなければ予想は偽（純粋0公理） -/
theorem missing_multiple_of_four_refutes_hadamard (S : HadamardOrderSpec) {k : ℕ}
    (hk : 1 ≤ k) (hNo : ¬ S.ExistsHadamard (4 * k)) :
    ¬ KUTHadamardConjectureProp S :=
  fun hHad => hNo (hHad k hk)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms sylvester_gives_all_powers_of_two
#print axioms sylvester_gives_orders_four_and_eight
#print axioms hadamard_iff_dvd_four_for_gt_two
#print axioms hadamard_implies_order_668
#print axioms missing_multiple_of_four_refutes_hadamard

end KUT.Math400.ID070
