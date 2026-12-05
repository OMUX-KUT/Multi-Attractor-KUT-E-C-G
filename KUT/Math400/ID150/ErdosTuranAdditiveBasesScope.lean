/-
  Module      : KUT.Math400.ID150.ErdosTuranAdditiveBasesScope
  Version     : v3.3.0 (Phase 18 Continuous ID001-ID160 Closure: ID150 Erdos-Turan Conjecture on Additive Bases, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID150
  Slug        : erdos-turan-conjecture-on-additive-bases
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID150

/-- 純粋構造再帰による相手要素数カウント（a + b = n となる b ∈ ys の個数） -/
def countPartner (a n : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => (if a + b == n then 1 else 0) + countPartner a n bs

/-- 有限リスト A 上の順序対表現数 r_A(n) = |{(a, b) ∈ A × A : a + b = n}| -/
def repCountAux (full : List ℕ) (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => countPartner a n full + repCountAux full n as

/-- 有限加法的基底片 A に対する表現数 r_A(n) -/
def repCount (A : List ℕ) (n : ℕ) : ℕ :=
  repCountAux A n A

/-- 区間 [0, k] の全整数が r_A(n) ≥ 1 を満たす判定 -/
def coversUpTo (A : List ℕ) : ℕ → Bool
  | 0 => if 1 ≤ repCount A 0 then true else false
  | k + 1 => (if 1 ≤ repCount A (k + 1) then true else false) && coversUpTo A k

/-- 2 次漸近加法的基底 A ⊆ ℕ と表現数関数 r_A(n) の契約仕様 -/
structure AdditiveBasisSpec where
  Basis : Type
  repFun : Basis → ℕ → ℕ
  /-- A が 2 次漸近基底（ある n₀ 以降のすべての整数 n ≥ n₀ で r_A(n) ≥ 1）である述語 -/
  IsAsymptoticBasis2 : Basis → Prop
  basis_eventually_pos :
    ∀ A : Basis, IsAsymptoticBasis2 A → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ repFun A n

/-- 表現数関数 r_A(n) の非有界性（limsup r_A(n) = ∞）述語 -/
def HasUnboundedReps (S : AdditiveBasisSpec) (A : S.Basis) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M < S.repFun A n

/--
  KUT-MATH-400-ID150 検証対象命題：加法的基底に関するエルデシュ・トゥラン予想（1941年、Prop 定義のみ）
  すべての 2 次漸近加法的基底 A ⊆ ℕ に対して、表現数関数 r_A(n) は非有界（limsup r_A(n) = ∞）である。
-/
def KUTErdosTuranBasisProp (S : AdditiveBasisSpec) : Prop :=
  ∀ A : S.Basis, S.IsAsymptoticBasis2 A → HasUnboundedReps S A

/-! ### 無条件・Zero-Sorry 検証定理群（具体基底片[0..4]のカーネル検証・2倍重複度保証・一様上界排除・漸近基底有界否定・反証対偶） -/

/-- 具体カーネル検証：A = [0, 1, 2, 3, 4] は [0, 8] の全整数を被覆し、特に r_A(4) = 5 を達成する（純粋0公理） -/
theorem concrete_finite_basis_rep_count_verified :
    coversUpTo [0, 1, 2, 3, 4] 8 = true ∧ repCount [0, 1, 2, 3, 4] 4 = 5 := by
  decide

/-- 予想が成立すれば、任意の 2 次漸近基底 A はある整数 n で r_A(n) ≥ 2（重複表現）を必ず持つ -/
theorem erdos_turan_forces_duplicate_representation (S : AdditiveBasisSpec)
    (hET : KUTErdosTuranBasisProp S) {A : S.Basis} (hB : S.IsAsymptoticBasis2 A) :
    ∃ n : ℕ, 2 ≤ S.repFun A n := by
  obtain ⟨n, hgt⟩ := hET A hB 1
  exact ⟨n, by omega⟩

/-- 表現数関数が非有界であるとき、r_A(n) ≤ B を満たす一様な有限上界 B は存在しない -/
theorem unbounded_reps_excludes_uniform_bound (S : AdditiveBasisSpec) {A : S.Basis}
    (hUnb : HasUnboundedReps S A) :
    ¬ ∃ B : ℕ, ∀ n : ℕ, S.repFun A n ≤ B := by
  intro ⟨B, hBound⟩
  obtain ⟨n, hgt⟩ := hUnb B
  have hle := hBound n
  omega

/-- エルデシュ・トゥラン予想の下では、いかなる 2 次漸近基底も有限上界 B 以下に表現数を抑え込めない -/
theorem erdos_turan_excludes_bounded_basis (S : AdditiveBasisSpec)
    (hET : KUTErdosTuranBasisProp S) {A : S.Basis} (hB : S.IsAsymptoticBasis2 A) :
    ¬ ∃ B : ℕ, ∀ n : ℕ, S.repFun A n ≤ B :=
  unbounded_reps_excludes_uniform_bound S (hET A hB)

/-- 反証対偶：ある 2 次漸近基底 A で全 n にわたり r_A(n) ≤ B となる有限上界 B が存在すれば予想は偽である -/
theorem bounded_asymptotic_basis_refutes_erdos_turan (S : AdditiveBasisSpec) {A : S.Basis}
    (hB : S.IsAsymptoticBasis2 A) {B : ℕ} (hBound : ∀ n : ℕ, S.repFun A n ≤ B) :
    ¬ KUTErdosTuranBasisProp S :=
  fun hET => erdos_turan_excludes_bounded_basis S hET hB ⟨B, hBound⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_finite_basis_rep_count_verified
#print axioms erdos_turan_forces_duplicate_representation
#print axioms unbounded_reps_excludes_uniform_bound
#print axioms erdos_turan_excludes_bounded_basis
#print axioms bounded_asymptotic_basis_refutes_erdos_turan

end KUT.Math400.ID150
