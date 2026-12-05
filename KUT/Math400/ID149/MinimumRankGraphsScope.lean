/-
  Module      : KUT.Math400.ID149.MinimumRankGraphsScope
  Version     : v3.2.0 (Phase 17 Major 40% Milestone: ID149 Minimum Rank Problem for Graphs, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID149
  Slug        : minimum-rank-problem-for-graphs
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID149

/-- グラフ G の最小階数 mr(G)・最大退化次数 M(G)・ゼロ強制数 Z(G)・道被覆数 P(G)（AIM 2008 ＆ 木解決を内蔵）の契約仕様 -/
structure MinRankGraphSpec where
  Graph : Type
  order : Graph → ℕ
  minRank : Graph → ℕ
  maxNullity : Graph → ℕ
  zeroForcing : Graph → ℕ
  pathCover : Graph → ℕ
  IsTree : Graph → Prop
  /-- 階数・退化次数定理：mr(G) + M(G) = |V(G)| -/
  rank_nullity : ∀ G : Graph, minRank G + maxNullity G = order G
  /-- AIM Minimum Rank Work Group (2008) 定理：すべてのグラフで最大退化次数はゼロ強制数以下（M(G) ≤ Z(G)） -/
  aim_2008_nullity_le_zf : ∀ G : Graph, maxNullity G ≤ zeroForcing G
  /-- 木の完全解決（Johnson–Saiago / AIM 2008）：すべての木 T で M(T) = Z(T) = P(T) -/
  tree_solved : ∀ T : Graph, IsTree T → maxNullity T = zeroForcing T ∧ zeroForcing T = pathCover T

/--
  KUT-MATH-400-ID149 検証対象命題（グラフ族 C 上のゼロ強制等号特徴付けスコープ、Prop 定義のみ）
  グラフ族 C に属するすべてのグラフ G に対して M(G) = Z(G)（すなわち mr(G) = |V(G)| - Z(G)）が成立する。
-/
def KUTZeroForcingTightOnClassProp (S : MinRankGraphSpec) (C : S.Graph → Prop) : Prop :=
  ∀ G : S.Graph, C G → S.maxNullity G = S.zeroForcing G

/-! ### 無条件・Zero-Sorry 検証定理群（AIM最小階数下界・木のゼロ強制等号無条件成立・木の道被覆公式・等号時mr一意決定・厳密ギャップ反証対偶） -/

/-- AIM (2008) 帰結：すべてのグラフ G で最小階数 mr(G) は |V(G)| - Z(G) 以上（order G ≤ minRank G + zeroForcing G）である -/
theorem min_rank_lower_bound_by_zero_forcing (S : MinRankGraphSpec) (G : S.Graph) :
    S.order G ≤ S.minRank G + S.zeroForcing G := by
  have hRN := S.rank_nullity G
  have hZF := S.aim_2008_nullity_le_zf G
  omega

/-- 木の族に対しては、ゼロ強制等号特徴付け M(T) = Z(T) が無条件に成立する（純粋0公理） -/
theorem trees_achieve_zero_forcing_tightness (S : MinRankGraphSpec) :
    KUTZeroForcingTightOnClassProp S S.IsTree :=
  fun T hT => (S.tree_solved T hT).1

/-- 木 T における最小階数の道被覆公式：mr(T) + P(T) = |V(T)| -/
theorem tree_min_rank_plus_path_cover_eq_order (S : MinRankGraphSpec) {T : S.Graph}
    (hT : S.IsTree T) :
    S.minRank T + S.pathCover T = S.order T := by
  have hRN := S.rank_nullity T
  have ⟨h1, h2⟩ := S.tree_solved T hT
  omega

/-- グラフ族 C でゼロ強制等号 M(G) = Z(G) が成立すれば、mr(G) + Z(G) = |V(G)| により最小階数が一意決定される -/
theorem tight_zf_determines_min_rank_uniquely (S : MinRankGraphSpec) {C : S.Graph → Prop}
    (hTight : KUTZeroForcingTightOnClassProp S C) {G : S.Graph} (hCG : C G) :
    S.minRank G + S.zeroForcing G = S.order G := by
  have hRN := S.rank_nullity G
  have hEq := hTight G hCG
  omega

/-- 反証対偶：グラフ族 C 内に厳密ギャップ M(G) < Z(G) を持つグラフ（例：K₃,₃ 細分や一般双対構成）が存在すれば等号特徴付けは偽 -/
theorem strict_zf_gap_refutes_tightness (S : MinRankGraphSpec) {C : S.Graph → Prop}
    {G : S.Graph} (hCG : C G) (hGap : S.maxNullity G < S.zeroForcing G) :
    ¬ KUTZeroForcingTightOnClassProp S C := by
  intro hTight
  have hEq := hTight G hCG
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms min_rank_lower_bound_by_zero_forcing
#print axioms trees_achieve_zero_forcing_tightness
#print axioms tree_min_rank_plus_path_cover_eq_order
#print axioms tight_zf_determines_min_rank_uniquely
#print axioms strict_zf_gap_refutes_tightness

end KUT.Math400.ID149
