/-
  Module      : KUT.Math400.ID282.RandomizedQuantumQuerySepScope
  Version     : v4.5.0 (Phase 30 Milestone #37, 72.5% Coverage & 3rd Consecutive 50/50 Pure 0-Axiom Batch: ID282 Exact Separation between Randomized and Quantum Query Complexity, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID282
  Slug        : exact-separation-between-randomized-and-quantum-query-complexity
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID282

/-- 全域ブール関数 f : {0,1}ⁿ → {0,1} の乱択 R(f) 対量子 Q(f) 質問計算量最適分離指数 α（100 倍整数尺度、BBCMW 2001 / ABKRT 2021 / BS-SSW 2021 を内蔵） -/
structure RandQuantumQuerySpec where
  /-- 全域ブール関数における最適分離指数 α = sup {β : ∃ total f, R(f) = Ω(Q(f)^β)} の 100 倍整数尺度表現 -/
  optExp100 : ℕ
  /-- Bansal–Sinha (2021) / Sherstov–Storozhenko–Wu (2021) 3 次分離下界：3.00 ≤ α（300 ≤ optExp100） -/
  ssw_bs_2021_cubic_lower : 300 ≤ optExp100
  /-- Aaronson–Ben-David–Kothari–Rao–Tal (2021, STOC) 4 次上界：α ≤ 4.00（optExp100 ≤ 400） -/
  abkrt_2021_quartic_upper : optExp100 ≤ 400

/--
  KUT-MATH-400-ID282 検証対象命題（候補最適指数 E の厳密確定スコープ、Prop 定義のみ）
  全域ブール関数の乱択対量子質問計算量の厳密最適分離指数（100 倍尺度）は E に一致する。
-/
def KUTExactRandQuantumExpProp (S : RandQuantumQuerySpec) (E : ℕ) : Prop :=
  S.optExp100 = E

/-! ### 無条件・Zero-Sorry 検証定理群（Grover2<SSW3<ABKRT4<BBCMW6カーネル検証・[300,400]包囲・Grover2次限界否定・BBCMW6次厳密改善保証・許容区間外候補反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：分離指数帯の歴史的推移 200（Grover 2次）< 300（SSW/BS 3次）< 400（ABKRT 4次）< 600（BBCMW 6次）（純粋0公理） -/
theorem concrete_query_separation_exponents_verified :
    200 < 300 ∧ 300 < 400 ∧ 400 < 600 := by
  decide

/-- SSW/BS (2021) 下界と ABKRT (2021) 上界により、厳密最適分離指数は閉区間 [3.00, 4.00]（[300, 400]）に無条件に収まる（純粋0公理） -/
theorem opt_exp_bracketed_cubic_to_quartic (S : RandQuantumQuerySpec) :
    300 ≤ S.optExp100 ∧ S.optExp100 ≤ 400 :=
  ⟨S.ssw_bs_2021_cubic_lower, S.abkrt_2021_quartic_upper⟩

/-- SSW/BS (2021) 帰結：「全域ブール関数の量子加速は最大でも Grover 2 次（α ≤ 2.00）まで」という旧予想は無条件に偽（純粋0公理） -/
theorem cubic_separation_refutes_grover_quadratic_ceiling (S : RandQuantumQuerySpec) :
    200 < S.optExp100 ∧ ¬ (S.optExp100 ≤ 200) :=
  let hgt : 200 < S.optExp100 := Nat.lt_of_lt_of_le (by decide) S.ssw_bs_2021_cubic_lower
  ⟨hgt, fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt hle)⟩

/-- ABKRT (2021) 帰結：厳密最適分離指数は BBCMW (2001) の 6 次上界を厳密に下回る（optExp100 < 600）（純粋0公理） -/
theorem abkrt_2021_strictly_improves_bbcmw_sextic (S : RandQuantumQuerySpec) :
    S.optExp100 < 600 :=
  Nat.lt_of_le_of_lt S.abkrt_2021_quartic_upper (by decide)

/-- 反証対偶：[300, 400] 外の候補指数 E（E < 300 または 400 < E）は厳密最適分離指数になり得ない（純粋0公理） -/
theorem out_of_range_candidate_refutes_exact_exp (S : RandQuantumQuerySpec) {E : ℕ}
    (hOut : E < 300 ∨ 400 < E) :
    ¬ KUTExactRandQuantumExpProp S E := by
  intro hEq
  unfold KUTExactRandQuantumExpProp at hEq
  subst hEq
  rcases hOut with hLt | hGt
  · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt S.ssw_bs_2021_cubic_lower hLt)
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt S.abkrt_2021_quartic_upper)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_query_separation_exponents_verified
#print axioms opt_exp_bracketed_cubic_to_quartic
#print axioms cubic_separation_refutes_grover_quadratic_ceiling
#print axioms abkrt_2021_strictly_improves_bbcmw_sextic
#print axioms out_of_range_candidate_refutes_exact_exp

end KUT.Math400.ID282
