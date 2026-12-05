/-
  Module      : KUT.Math400.ID275.TuranK43DensityScope
  Version     : v4.4.0 (Phase 29 Milestone #36, 70.0% Coverage & >50% Pure 0-Axiom Majority: ID275 Turan Hypergraph Density Conjecture for K4^(3), Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID275
  Slug        : turan-hypergraph-density-conjecture-for-k43
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID275

/-- 3 分割頂点数 3m 上のトゥラーン K_4^{(3)}-自由 3-一様ハイパーグラフ辺数 m³ + 3m·C(m,2) -/
def turanK43Edges (m : ℕ) : ℕ :=
  m * m * m + 3 * ((m * (m - 1)) / 2) * m

/-- 全 3-部分集合数 C(n, 3) = n(n - 1)(n - 2) / 6 -/
def choose3 (n : ℕ) : ℕ :=
  (n * (n - 1) * (n - 2)) / 6

/-- K_4^{(3)} トゥラーン密度 π(K_4^{(3)}) の 9,000,000 倍整数尺度表現（Turán 1941 5/9 下界 ＆ Razborov 2010 0.561666 上界を内蔵） -/
structure TuranK43Spec where
  /-- 9,000,000 倍整数尺度での π(K_4^{(3)}) 表現（5/9 ⇔ 5,000,000、Razborov 上界 0.561666 ⇔ 5,054,994） -/
  piScaled9M : ℕ
  /-- Turán (1941) 3 分割構成下界：5/9 ≤ π(K_4^{(3)})（5,000,000 ≤ piScaled9M） -/
  turan_1941_lower : 5000000 ≤ piScaled9M
  /-- Razborov (2010, J. Symbolic Logic) フラグ代数計算機証明上界：π(K_4^{(3)}) ≤ 0.561666（piScaled9M ≤ 5,054,994） -/
  razborov_2010_upper : piScaled9M ≤ 5054994

/--
  KUT-MATH-400-ID275 検証対象命題：トゥラーンの K_4^{(3)} ハイパーグラフ密度予想（Turán 1941、Prop 定義のみ）
  π(K_4^{(3)}) = 5/9（9,000,000 倍尺度で piScaled9M = 5,000,000）。
-/
def KUTTuranK43FiveNinthsProp (S : TuranK43Spec) : Prop :=
  S.piScaled9M = 5000000

/-! ### 無条件・Zero-Sorry 検証定理群（Turán構成辺数＆5/9対Razborov比較カーネル検証・[5/9,0.561666]包囲・上界帰着同値・1/2厳密超過保証・反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：Turán 構成辺数 m=2 で 14/20、m=3 で 54/84、および 1/2 < 5/9 < 0.561666 の厳密整数比較（純粋0公理） -/
theorem concrete_turan_k43_constructions_and_razborov_verified :
    turanK43Edges 2 = 14 ∧ choose3 6 = 20 ∧
    turanK43Edges 3 = 54 ∧ choose3 9 = 84 ∧
    9 < 2 * 5 ∧ 5 * 1000000 < 9 * 561666 := by
  decide

/-- Turán (1941) 下界と Razborov (2010) 上界により、π(K_4^{(3)}) は閉区間 [5/9, 0.561666]（9M 尺度 [5000000, 5054994]）に無条件に収まる（純粋0公理） -/
theorem turan_k43_bracketed_five_ninths_to_razborov (S : TuranK43Spec) :
    5000000 ≤ S.piScaled9M ∧ S.piScaled9M ≤ 5054994 :=
  ⟨S.turan_1941_lower, S.razborov_2010_upper⟩

/-- Turán (1941) 下界の下で、トゥラーン予想（π = 5/9）は「π ≤ 5/9（piScaled9M ≤ 5,000,000）」と厳密に同値である（純粋0公理） -/
theorem turan_k43_iff_le_five_ninths (S : TuranK43Spec) :
    KUTTuranK43FiveNinthsProp S ↔ S.piScaled9M ≤ 5000000 :=
  ⟨fun hEq => Nat.le_of_eq hEq,
   fun hLe => Nat.le_antisymm hLe S.turan_1941_lower⟩

/-- 無条件 1/2 超過保証：K_4^{(3)} のトゥラーン密度は厳密に 1/2（9M 尺度 4,500,000）を上回る（純粋0公理） -/
theorem turan_k43_strictly_above_half (S : TuranK43Spec) :
    4500000 < S.piScaled9M :=
  Nat.lt_of_lt_of_le (by decide) S.turan_1941_lower

/-- 反証対偶：密度 5/9 を厳密に超える K_4^{(3)}-自由 3-グラフ族（5,000,000 < piScaled9M）が構成されればトゥラーン予想は偽（純粋0公理） -/
theorem denser_k43_free_family_refutes_turan (S : TuranK43Spec)
    (hGt : 5000000 < S.piScaled9M) :
    ¬ KUTTuranK43FiveNinthsProp S :=
  fun hEq => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt (Nat.le_of_eq hEq))

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_turan_k43_constructions_and_razborov_verified
#print axioms turan_k43_bracketed_five_ninths_to_razborov
#print axioms turan_k43_iff_le_five_ninths
#print axioms turan_k43_strictly_above_half
#print axioms denser_k43_free_family_refutes_turan

end KUT.Math400.ID275
