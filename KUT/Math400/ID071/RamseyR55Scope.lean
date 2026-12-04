/-
  Module      : KUT.Math400.ID071.RamseyR55Scope
  Version     : v1.9.1 (Cross-Domain Cluster [Extremal Combinatorics]: ID071 Exact Ramsey Number R(5,5), Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID071
  Slug        : exact-determination-of-ramsey-number-r-5-5
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID071

/-- 二項係数 C(n, k) の計算可能な標準再帰定義 -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- 2色ラムゼー数仕様契約（単調性・最小性・エルデシュ＝セケレシュ再帰上界を内蔵） -/
structure RamseySpec where
  /-- N 頂点完全グラフの任意の2辺彩色が単色 K_s または単色 K_t を強制する述語 -/
  ForcesMonochromatic : ℕ → ℕ → ℕ → Prop
  /-- 頂点数に関する上方単調性 -/
  forces_mono : ∀ {s t N M : ℕ}, N ≤ M → ForcesMonochromatic s t N → ForcesMonochromatic s t M
  /-- ラムゼー数 R(s, t) -/
  R : ℕ → ℕ → ℕ
  /-- R(s, t) は強制性を満たす -/
  R_forces : ∀ s t : ℕ, ForcesMonochromatic s t (R s t)
  /-- R(s, t) の最小性：N < R(s, t) には回避2彩色が存在する -/
  R_minimal : ∀ {s t N : ℕ}, ForcesMonochromatic s t N → R s t ≤ N
  /-- エルデシュ・セケレシュ再帰上界：R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t) -/
  erdos_szekeres : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → R (s + 1) (t + 1) ≤ R s (t + 1) + R (s + 1) t

/--
  KUT-MATH-400-ID071 検証対象命題：R(5, 5) = 43 予想（厳密決定候補の代表命題、Prop 定義のみ）
-/
def KUTRamseyR55Equals43Prop (G : RamseySpec) : Prop :=
  G.R 5 5 = 43

/-! ### 無条件・Zero-Sorry 検証定理群（既知区間6候補限定・ES上界50・回避グラフ下界43・上方単調性・二項係数階層） -/

/-- 既知の厳密挟み撃ち区間 43 ≤ R(5,5) ≤ 48（Exoo 1989 / Angeltveit–McKay 2017）の残余候補は厳密に6値のみ -/
theorem ramsey_5_5_known_window_six_candidates (G : RamseySpec)
    (hLo : 43 ≤ G.R 5 5) (hHi : G.R 5 5 ≤ 48) :
    G.R 5 5 = 43 ∨ G.R 5 5 = 44 ∨ G.R 5 5 = 45 ∨
    G.R 5 5 = 46 ∨ G.R 5 5 = 47 ∨ G.R 5 5 = 48 := by
  omega

/-- 既知値 R(4, 5) = R(5, 4) = 25 とエルデシュ・セケレシュ不等式から古典上界 R(5, 5) ≤ 50 が従う -/
theorem erdos_szekeres_implies_r55_le_50 (G : RamseySpec)
    (h45 : G.R 4 5 = 25) (h54 : G.R 5 4 = 25) :
    G.R 5 5 ≤ 50 := by
  have hES : G.R 5 5 ≤ G.R 4 5 + G.R 5 4 := G.erdos_szekeres 4 4 (by omega) (by omega)
  omega

/-- Exoo (1989) 型下界原理：42 頂点で強制が成り立たない（回避2彩色が存在する）ならば 43 ≤ R(5, 5) -/
theorem avoiding_42_implies_r55_ge_43 (G : RamseySpec)
    (hAvoid42 : ¬ G.ForcesMonochromatic 5 5 42) :
    43 ≤ G.R 5 5 := by
  by_contra hlt
  have hle : G.R 5 5 ≤ 42 := by omega
  exact hAvoid42 (G.forces_mono hle (G.R_forces 5 5))

/-- 強制性の上方閉包：43 頂点で単色 K_5 が強制されるならば、R(5, 5) = 43 と既知下界 43 の一致が確定する -/
theorem forces_43_and_lower_43_implies_exact_43 (G : RamseySpec)
    (hLo : 43 ≤ G.R 5 5) (hF43 : G.ForcesMonochromatic 5 5 43) :
    KUTRamseyR55Equals43Prop G := by
  have hHi : G.R 5 5 ≤ 43 := G.R_minimal hF43
  unfold KUTRamseyR55Equals43Prop
  omega

/-- 古典二項係数上界 C(2k-2, k-1) の厳密カーネル検証（R(3,3)=6=C(4,2), R(4,4)=18≤20=C(6,3), 48≤70=C(8,4)） -/
theorem classical_binomial_ramsey_hierarchy :
    binom 4 2 = 6 ∧ binom 6 3 = 20 ∧ binom 8 4 = 70 ∧ 48 < binom 8 4 := by
  decide

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms ramsey_5_5_known_window_six_candidates
#print axioms erdos_szekeres_implies_r55_le_50
#print axioms avoiding_42_implies_r55_ge_43
#print axioms forces_43_and_lower_43_implies_exact_43
#print axioms classical_binomial_ramsey_hierarchy

end KUT.Math400.ID071
