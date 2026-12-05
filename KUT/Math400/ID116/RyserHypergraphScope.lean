/-
  Module      : KUT.Math400.ID116.RyserHypergraphScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID116 Ryser's Hypergraph Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID116
  Slug        : ryser-s-hypergraph-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID116

/-- r-部 r-一様ハイパーグラフの横断数 τ(H)・マッチング数 ν(H)（König 1931 ＆ Aharoni 2001 を内蔵）の契約仕様 -/
structure RPartiteHypergraphSpec where
  Hypergraph : Type
  /-- 均一性・部数 r ≥ 2 -/
  rank : Hypergraph → ℕ
  rank_ge_two : ∀ H : Hypergraph, 2 ≤ rank H
  /-- 横断数（最小頂点被覆数）τ(H) -/
  tau : Hypergraph → ℕ
  /-- マッチング数（最大互いに素な辺集合サイズ）ν(H) -/
  nu : Hypergraph → ℕ
  /-- 自明上下界：ν(H) ≤ τ(H) ≤ r · ν(H) -/
  nu_le_tau : ∀ H : Hypergraph, nu H ≤ tau H
  tau_le_rank_mul_nu : ∀ H : Hypergraph, tau H ≤ rank H * nu H
  /-- König (1931) 定理（r = 2）：すべての二部グラフで τ(H) = ν(H) -/
  konig_r2 : ∀ H : Hypergraph, rank H = 2 → tau H = nu H
  /-- Aharoni (2001) 定理（r = 3）：すべての 3-部 3-一様ハイパーグラフで τ(H) ≤ 2 · ν(H) -/
  aharoni_2001_r3 : ∀ H : Hypergraph, rank H = 3 → tau H ≤ 2 * nu H

/--
  KUT-MATH-400-ID116 検証対象命題：ライザーのハイパーグラフ予想（1971年、Prop 定義のみ）
  すべての r-部 r-一様ハイパーグラフ H（r ≥ 2）に対して τ(H) ≤ (r - 1) · ν(H) である。
-/
def KUTRyserHypergraphProp (S : RPartiteHypergraphSpec) : Prop :=
  ∀ H : S.Hypergraph, S.tau H ≤ (S.rank H - 1) * S.nu H

/-! ### 無条件・Zero-Sorry 検証定理群（最小未解決r=4での3ν上界・挟み撃ち不等式・r=2,3既解決統合・反例r≥4強制・反証対偶） -/

/-- ライザー予想が成立すれば、最小の未解決次数 r = 4 の 4-部ハイパーグラフで τ(H) ≤ 3 · ν(H) が成り立つ -/
theorem ryser_implies_r4_three_nu (S : RPartiteHypergraphSpec)
    (hR : KUTRyserHypergraphProp S) {H : S.Hypergraph} (hr4 : S.rank H = 4) :
    S.tau H ≤ 3 * S.nu H := by
  have h := hR H
  rw [hr4] at h
  omega

/-- ライザー予想の下では、すべての r-部ハイパーグラフで ν(H) ≤ τ(H) ≤ (r - 1) · ν(H) が成立する（純粋0公理） -/
theorem ryser_brackets_tau_between_nu_and_rm1_nu (S : RPartiteHypergraphSpec)
    (hR : KUTRyserHypergraphProp S) (H : S.Hypergraph) :
    S.nu H ≤ S.tau H ∧ S.tau H ≤ (S.rank H - 1) * S.nu H :=
  ⟨S.nu_le_tau H, hR H⟩

/-- 既解決低次元統合：König（r = 2）および Aharoni（r = 3）により r ≤ 3 のハイパーグラフはすべて無条件にライザー不等式を満たす -/
theorem konig_and_aharoni_solve_rank_le_three (S : RPartiteHypergraphSpec) {H : S.Hypergraph}
    (hr3 : S.rank H ≤ 3) :
    S.tau H ≤ (S.rank H - 1) * S.nu H := by
  have hge2 := S.rank_ge_two H
  have hcases : S.rank H = 2 ∨ S.rank H = 3 := by omega
  rcases hcases with h2 | h3
  · have hk := S.konig_r2 H h2
    rw [h2]
    omega
  · have ha := S.aharoni_2001_r3 H h3
    rw [h3]
    omega

/-- König–Aharoni 対偶：ライザー予想の反例（(r - 1) · ν(H) < τ(H)）が存在するなら、その次数は必ず 4 以上（4 ≤ r）である -/
theorem ryser_counterexample_forces_rank_ge_four (S : RPartiteHypergraphSpec) {H : S.Hypergraph}
    (hFail : (S.rank H - 1) * S.nu H < S.tau H) :
    4 ≤ S.rank H := by
  by_cases hr3 : S.rank H ≤ 3
  · have hOK := konig_and_aharoni_solve_rank_le_three S hr3
    omega
  · omega

/-- 反証対偶：(r - 1) · ν(H) < τ(H) を満たす r-部 r-一様ハイパーグラフが存在すればライザー予想は偽である -/
theorem large_transversal_refutes_ryser (S : RPartiteHypergraphSpec) {H : S.Hypergraph}
    (hFail : (S.rank H - 1) * S.nu H < S.tau H) :
    ¬ KUTRyserHypergraphProp S := by
  intro hR
  have hOK := hR H
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms ryser_implies_r4_three_nu
#print axioms ryser_brackets_tau_between_nu_and_rm1_nu
#print axioms konig_and_aharoni_solve_rank_le_three
#print axioms ryser_counterexample_forces_rank_ge_four
#print axioms large_transversal_refutes_ryser

end KUT.Math400.ID116
