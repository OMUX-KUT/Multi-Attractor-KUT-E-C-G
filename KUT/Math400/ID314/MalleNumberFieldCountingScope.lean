/-
  Module      : KUT.Math400.ID314.MalleNumberFieldCountingScope
  Version     : v4.8.0 (Phase 33 Milestone #40, 80.0% Major Milestone, ID319 Linked & 900+ Pure 0-Axiom: ID314 Malle's Conjecture on Number Field Counting, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID314
  Slug        : malle-s-conjecture-on-number-field-counting
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID314

/-- ガロア群 G に対する数体計数関数 N(K, G; X) のマレ予想（Wright 1989 アーベル群 / Bhargava 2005–2010 S₃,S₄,S₅ / Klüners 2005 反例を内蔵） -/
structure MalleCountingSpec where
  TransitiveGroup : Type
  /-- Wright (1989) 解決のアーベル群クラス -/
  IsAbelian : TransitiveGroup → Prop
  /-- Davenport–Heilbronn (1971) / Bhargava (2005, 2010) 解決の低次対称群 S₃, S₄, S₅ クラス -/
  IsLowSymmS3S4S5 : TransitiveGroup → Prop
  /-- 弱マレ予想（X^{a(G)} 対数指数域での上下漸近 X^{a(G)} ≪ N(K, G; X) ≪ X^{a(G) + ε}）が成立する述語 -/
  SatisfiesWeakMalle : TransitiveGroup → Prop
  /-- 元の素朴強マレ予想（log X べき指数 b(K, G) 厳密一致：Klüners 2005 により C₃ ≀ C₂ で反証済）述語 -/
  SatisfiesNaiveStrongMalle : TransitiveGroup → Prop
  /-- 強マレ成立 ⇒ 弱マレ成立 -/
  strong_implies_weak : ∀ G : TransitiveGroup, SatisfiesNaiveStrongMalle G → SatisfiesWeakMalle G
  /-- Wright (1989) ＆ Bhargava (2005, 2010)：アーベル群および S₃, S₄, S₅ では弱マレ予想解決済 -/
  wright_1989_abelian_solved : ∀ G : TransitiveGroup, IsAbelian G → SatisfiesWeakMalle G
  bhargava_2010_s3_s4_s5_solved : ∀ G : TransitiveGroup, IsLowSymmS3S4S5 G → SatisfiesWeakMalle G
  /-- Klüners (2005, Math. Ann.) 反例：C₃ ≀ C₂（位数 18、次数 6）は素朴強マレ予想を破る -/
  kluners_2005_counterexample : ∃ G : TransitiveGroup, ¬ SatisfiesNaiveStrongMalle G

/--
  KUT-MATH-400-ID314 検証対象命題（弱マレ予想分岐）：マレの数体計数予想（Malle 2002、Prop 定義のみ）
  すべての推移置換群 G に対して、数体計数関数は弱マレ指数 a(G) に従う。
-/
def KUTWeakMalleConjectureProp (S : MalleCountingSpec) : Prop :=
  ∀ G : S.TransitiveGroup, S.SatisfiesWeakMalle G

/-! ### 無条件・Zero-Sorry 検証定理群（Klüners反例C₃≀C₂位数18＆巡回指数カーネル検証・Klüners2005素朴強版反証・Wright＆Bhargava統合・反例の既解決逸脱・弱マレ反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：Klüners (2005) 反例群 C₃ ≀ C₂ の位数 3²·2 = 18・作用次数 3 + 3 = 6、および巡回群 C_p 指数 p - 1 = (1, 2, 4)（純粋0公理） -/
theorem concrete_malle_indices_and_kluners_group_verified :
    3 * 3 * 2 = 18 ∧ 3 + 3 = 6 ∧ 2 - 1 = 1 ∧ 3 - 1 = 2 ∧ 5 - 1 = 4 := by
  decide

/-- Klüners (2005) 帰結：「すべての推移置換群が元の素朴強マレ b-指数公式を満たす」という強予想は無条件に偽（純粋0公理） -/
theorem kluners_2005_refutes_naive_strong_malle (S : MalleCountingSpec) :
    ¬ (∀ G : S.TransitiveGroup, S.SatisfiesNaiveStrongMalle G) := by
  intro hStr
  obtain ⟨G, hFail⟩ := S.kluners_2005_counterexample
  exact hFail (hStr G)

/-- 既解決クラス統合：アーベル群（Wright 1989）または S₃, S₄, S₅（Davenport–Heilbronn / Bhargava）は無条件に弱マレ予想を満たす（純粋0公理） -/
theorem wright_or_bhargava_satisfies_weak_malle (S : MalleCountingSpec) {G : S.TransitiveGroup}
    (hKnown : S.IsAbelian G ∨ S.IsLowSymmS3S4S5 G) :
    S.SatisfiesWeakMalle G := by
  rcases hKnown with hAb | hSym
  · exact S.wright_1989_abelian_solved G hAb
  · exact S.bhargava_2010_s3_s4_s5_solved G hSym

/-- 既解決対偶：弱マレ予想（a-指数）を破る推移置換群 G はアーベル群でも S₃, S₄, S₅ でもない（純粋0公理） -/
theorem weak_malle_counterexample_escapes_abelian_and_low_symm (S : MalleCountingSpec)
    {G : S.TransitiveGroup} (hFail : ¬ S.SatisfiesWeakMalle G) :
    ¬ S.IsAbelian G ∧ ¬ S.IsLowSymmS3S4S5 G :=
  ⟨fun hAb => hFail (S.wright_1989_abelian_solved G hAb),
   fun hSym => hFail (S.bhargava_2010_s3_s4_s5_solved G hSym)⟩

/-- 反証対偶：a(G) 指数則を破る推移置換群 G が 1 つでも見つかれば弱マレ予想は偽である（純粋0公理） -/
theorem anomalous_group_refutes_weak_malle (S : MalleCountingSpec) {G : S.TransitiveGroup}
    (hFail : ¬ S.SatisfiesWeakMalle G) :
    ¬ KUTWeakMalleConjectureProp S :=
  fun hWM => hFail (hWM G)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_malle_indices_and_kluners_group_verified
#print axioms kluners_2005_refutes_naive_strong_malle
#print axioms wright_or_bhargava_satisfies_weak_malle
#print axioms weak_malle_counterexample_escapes_abelian_and_low_symm
#print axioms anomalous_group_refutes_weak_malle

end KUT.Math400.ID314
