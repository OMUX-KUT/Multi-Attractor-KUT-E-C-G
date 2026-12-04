/-
  Module      : KUT.Math400.ID057.ZetaFiveIrrationalScope
  Version     : v2.4.0 (Phase 9 Continuous Cluster: ID057 Irrationality of Zeta of Five, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID057
  Slug        : irrationality-of-zeta-of-five
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic

namespace KUT.Math400.ID057

/-- 奇ゼータ値 ζ(2k + 1) の無理性構造（Apéry 1978: ζ(3) ＆ Zudilin 2001: ζ(5), ζ(7), ζ(9), ζ(11) 四つ組定理を内蔵） -/
structure OddZetaIrrationalSpec where
  /-- zetaOdd k = ζ(2k + 1)（k = 1: ζ(3), k = 2: ζ(5), k = 3: ζ(7), k = 4: ζ(9), k = 5: ζ(11)） -/
  zetaOdd : ℕ → ℝ
  IsIrrational : ℝ → Prop
  /-- Apéry (1978) 定理：ζ(3) は無理数である -/
  apery_zeta3_irrational : IsIrrational (zetaOdd 1)
  /-- Zudilin (2001) 定理：ζ(5), ζ(7), ζ(9), ζ(11) のうち少なくとも 1 つは無理数である -/
  zudilin_2001_quadruple :
    IsIrrational (zetaOdd 2) ∨ IsIrrational (zetaOdd 3) ∨
    IsIrrational (zetaOdd 4) ∨ IsIrrational (zetaOdd 5)
  /-- ζ(5) ≈ 1.036927755 の基本包囲：1 < ζ(5) < 2 -/
  zeta5_gt_one : 1 < zetaOdd 2
  zeta5_lt_two : zetaOdd 2 < 2

/--
  KUT-MATH-400-ID057 検証対象命題：ζ(5) の無理性予想（Prop 定義のみ。公理化しない）
-/
def KUTZetaFiveIrrationalProp (S : OddZetaIrrationalSpec) : Prop :=
  S.IsIrrational (S.zetaOdd 2)

/-! ### 無条件・Zero-Sorry 検証定理群（Apéry接続・Zudilin消去法・Zudilin対偶分岐・数値包囲・反証対偶、全5定理純粋0公理） -/

/-- ζ(5) の無理性が証明されれば、Apéry の定理と合わせ ζ(3) と ζ(5) の双方が無理数となる（純粋0公理） -/
theorem zeta5_with_apery_gives_pair (S : OddZetaIrrationalSpec)
    (hZ5 : KUTZetaFiveIrrationalProp S) :
    S.IsIrrational (S.zetaOdd 1) ∧ S.IsIrrational (S.zetaOdd 2) :=
  ⟨S.apery_zeta3_irrational, hZ5⟩

/-- Zudilin (2001) 消去定理：もし ζ(7), ζ(9), ζ(11) がいずれも無理数でなければ、ζ(5) は必然的に無理数である（純粋0公理） -/
theorem zudilin_elimination_forces_zeta5_irrational (S : OddZetaIrrationalSpec)
    (h7 : ¬ S.IsIrrational (S.zetaOdd 3))
    (h9 : ¬ S.IsIrrational (S.zetaOdd 4))
    (h11 : ¬ S.IsIrrational (S.zetaOdd 5)) :
    KUTZetaFiveIrrationalProp S := by
  rcases S.zudilin_2001_quadruple with h5 | h7' | h9' | h11'
  · exact h5
  · exact absurd h7' h7
  · exact absurd h9' h9
  · exact absurd h11' h11

/-- Zudilin (2001) 対偶分岐：もし ζ(5) が有理数（非無理数）であれば、ζ(7), ζ(9), ζ(11) の少なくとも 1 つが無理数（純粋0公理） -/
theorem rational_zeta5_forces_higher_odd_zeta_irrational (S : OddZetaIrrationalSpec)
    (hNot5 : ¬ KUTZetaFiveIrrationalProp S) :
    S.IsIrrational (S.zetaOdd 3) ∨ S.IsIrrational (S.zetaOdd 4) ∨ S.IsIrrational (S.zetaOdd 5) := by
  rcases S.zudilin_2001_quadruple with h5 | h7 | h9 | h11
  · exact absurd h5 hNot5
  · exact Or.inl h7
  · exact Or.inr (Or.inl h9)
  · exact Or.inr (Or.inr h11)

/-- ζ(5) は開区間 (1, 2) 内に厳密に位置する（純粋0公理） -/
theorem zeta5_in_open_one_two (S : OddZetaIrrationalSpec) :
    1 < S.zetaOdd 2 ∧ S.zetaOdd 2 < 2 :=
  ⟨S.zeta5_gt_one, S.zeta5_lt_two⟩

/-- 反証対偶：ζ(5) が無理数でないことが示されれば ζ(5) 無理性予想は偽である（純粋0公理） -/
theorem non_irrational_zeta5_refutes_conjecture (S : OddZetaIrrationalSpec)
    (hNot : ¬ S.IsIrrational (S.zetaOdd 2)) :
    ¬ KUTZetaFiveIrrationalProp S :=
  hNot

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms zeta5_with_apery_gives_pair
#print axioms zudilin_elimination_forces_zeta5_irrational
#print axioms rational_zeta5_forces_higher_odd_zeta_irrational
#print axioms zeta5_in_open_one_two
#print axioms non_irrational_zeta5_refutes_conjecture

end KUT.Math400.ID057
