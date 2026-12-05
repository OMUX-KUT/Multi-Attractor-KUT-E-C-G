/-
  Module      : KUT.Math400.ID140.OctalGamesPeriodicityScope
  Version     : v3.2.0 (Phase 17 Major 40% Milestone: ID140 Periodicity of Octal Games Sprague-Grundy Values, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID140
  Slug        : periodicity-of-octal-games-sprague-grundy-values
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID140

/-- 純粋構造再帰によるリスト要素取得（API非依存・カーネル decide 完全簡約対応） -/
def natGet : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => natGet xs i

/-- 純粋構造再帰による 8 ビット排他的論理和（ニム和 ⊕） -/
def bitXorAux (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if a == 0 && b == 0 then 0
    else
      let bit := if a % 2 == b % 2 then 0 else 1
      bit + 2 * bitXorAux (a / 2) (b / 2) fuel

/-- 純粋構造再帰によるリスト所属判定 -/
def natMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || natMem x ys

/-- 最小除外非負整数（mex）の純粋構造再帰計算 -/
def mexAux (xs : List ℕ) (cand : ℕ) : ℕ → ℕ
  | 0 => cand
  | fuel + 1 => if natMem cand xs then mexAux xs (cand + 1) fuel else cand

/-- ケイルズ（0.77）の遷移先ニム和列生成 -/
def kaylesOptsAux (prev : List ℕ) (m i : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 =>
    bitXorAux (natGet prev i) (natGet prev (m - i)) 8 :: kaylesOptsAux prev m (i + 1) fuel

/-- ケイルズ（0.77）の Sprague–Grundy 値テーブルの 1 ステップ伸長 -/
def kaylesNext (prev : List ℕ) : List ℕ :=
  let n := prev.length
  let opts1 := if 1 ≤ n then kaylesOptsAux prev (n - 1) 0 n else []
  let opts2 := if 2 ≤ n then kaylesOptsAux prev (n - 2) 0 (n - 1) else []
  let opts := opts1 ++ opts2
  prev ++ [mexAux opts 0 (opts.length + 1)]

/-- ケイルズ（0.77）の G(0), …, G(k) テーブル -/
def kaylesTable : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => kaylesNext (kaylesTable k)

/-- 有限 8 進ゲーム（Octal Game）の Sprague–Grundy 列および究極周期性の契約仕様 -/
structure OctalGameSpec where
  Game : Type
  IsFiniteOctal : Game → Prop
  grundy : Game → ℕ → ℕ
  /-- 代表的未解決有限 8 進ゲーム 0.6（最小未解決コード） -/
  game06 : Game
  game06_finite : IsFiniteOctal game06
  /-- 究極周期的であれば Sprague–Grundy 値は一様に有界である -/
  periodic_implies_bounded :
    ∀ G : Game,
      (∃ p n₀ : ℕ, 1 ≤ p ∧ ∀ n : ℕ, n₀ ≤ n → grundy G (n + p) = grundy G n) →
      (∃ B : ℕ, ∀ n : ℕ, grundy G n ≤ B)

/-- 究極周期性述語：ある周期 p ≥ 1 と前周期 n₀ が存在し全 n ≥ n₀ で G(n + p) = G(n) -/
def IsEventuallyPeriodic (S : OctalGameSpec) (G : S.Game) : Prop :=
  ∃ p n₀ : ℕ, 1 ≤ p ∧ ∀ n : ℕ, n₀ ≤ n → S.grundy G (n + p) = S.grundy G n

/--
  KUT-MATH-400-ID140 検証対象命題：リチャード・ガイの有限 8 進ゲーム究極周期性予想（Prop 定義のみ）
  すべての有限 8 進ゲーム G の Sprague–Grundy 数列は究極的に周期的である。
-/
def KUTOctalPeriodicityProp (S : OctalGameSpec) : Prop :=
  ∀ G : S.Game, S.IsFiniteOctal G → IsEventuallyPeriodic S G

/-! ### 無条件・Zero-Sorry 検証定理群（ケイルズ0.77初期8値カーネル検証・任意倍周期シフト帰納法・有界性導出・0.6適用・反証対偶、全5定理純粋0公理） -/

/-- 具体計算検証：代表的な有限 8 進ゲーム Kayles（0.77）の初期 8 値 G(0..7) = [0, 1, 2, 3, 1, 4, 3, 2] のカーネル検証（純粋0公理） -/
theorem kayles_initial_grundy_values_verified :
    kaylesTable 7 = [0, 1, 2, 3, 1, 4, 3, 2] := by
  decide

/-- 構造帰納法：究極周期 p を持つ数列では任意の自然数倍率 k に対し G(n + k · p) = G(n)（n ≥ n₀）が成立する（純粋0公理） -/
theorem eventually_periodic_shift_multiple (S : OctalGameSpec) {G : S.Game} {p n₀ : ℕ}
    (hPer : ∀ n : ℕ, n₀ ≤ n → S.grundy G (n + p) = S.grundy G n) :
    ∀ k n : ℕ, n₀ ≤ n → S.grundy G (n + k * p) = S.grundy G n := by
  intro k
  induction k with
  | zero =>
    intro n _
    rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    intro n hn
    have hstep : n + (k + 1) * p = (n + k * p) + p := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    rw [hstep, hPer (n + k * p) (Nat.le_trans hn (Nat.le_add_right n (k * p))), ih n hn]

/-- 周期性予想が成立すれば、すべての有限 8 進ゲームの Sprague–Grundy 値列は有界である（純粋0公理） -/
theorem octal_periodicity_implies_bounded_values (S : OctalGameSpec)
    (hP : KUTOctalPeriodicityProp S) {G : S.Game} (hFin : S.IsFiniteOctal G) :
    ∃ B : ℕ, ∀ n : ℕ, S.grundy G n ≤ B :=
  S.periodic_implies_bounded G (hP G hFin)

/-- 周期性予想が成立すれば、最小の代表的未解決有限 8 進ゲーム 0.6 も究極周期的である（純粋0公理） -/
theorem octal_periodicity_covers_game06 (S : OctalGameSpec)
    (hP : KUTOctalPeriodicityProp S) :
    IsEventuallyPeriodic S S.game06 :=
  hP S.game06 S.game06_finite

/-- 反証対偶：非周期的な有限 8 進ゲーム G（例：非有界な Sprague–Grundy 列を持つゲーム）が 1 つでも存在すれば予想は偽（純粋0公理） -/
theorem aperiodic_finite_octal_refutes_conjecture (S : OctalGameSpec) {G : S.Game}
    (hFin : S.IsFiniteOctal G) (hA : ¬ IsEventuallyPeriodic S G) :
    ¬ KUTOctalPeriodicityProp S :=
  fun hP => hA (hP G hFin)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms kayles_initial_grundy_values_verified
#print axioms eventually_periodic_shift_multiple
#print axioms octal_periodicity_implies_bounded_values
#print axioms octal_periodicity_covers_game06
#print axioms aperiodic_finite_octal_refutes_conjecture

end KUT.Math400.ID140
