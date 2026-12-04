/-
  Module      : KUT.Math400.ID058.NormalityOfPiScope
  Version     : v2.4.0 (Phase 9 Continuous Cluster: ID058 Normality of Pi, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID058
  Slug        : normality-of-pi
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID058

/-- 円周率 π の基数 b 展開における正規性・単純正規性（Maxfield 1953 冪基数不変性を内蔵）の契約仕様 -/
structure PiNormalitySpec where
  /-- π が基数 b ≥ 2 で単純正規（各桁 0..b-1 の出現頻度が 1/b）である述語 -/
  IsSimplyNormalInBase : ℕ → Prop
  /-- π が基数 b ≥ 2 で正規（長さ k の全ブロック出現頻度が b^{-k}）である述語 -/
  IsNormalInBase : ℕ → Prop
  /-- 定義的含意：基数 b で正規ならば単純正規である -/
  normal_implies_simply_normal : ∀ b : ℕ, 2 ≤ b → IsNormalInBase b → IsSimplyNormalInBase b
  /-- Maxfield (1953) 定理：基数 b での正規性は任意の正整数冪 b^m（m ≥ 1）での正規性を導く -/
  maxfield_power_base : ∀ b m : ℕ, 2 ≤ b → 1 ≤ m → IsNormalInBase b → IsNormalInBase (b ^ m)

/--
  KUT-MATH-400-ID058 検証対象命題：円周率 π の絶対正規性予想（Prop 定義のみ。公理化しない）
  すべての整数基数 b ≥ 2 に対して π は b-進正規数である。
-/
def KUTPiAbsolutelyNormalProp (S : PiNormalitySpec) : Prop :=
  ∀ b : ℕ, 2 ≤ b → S.IsNormalInBase b

/-! ### 無条件・Zero-Sorry 検証定理群（2進＆10進正規性・全基数単純正規・2進⇒16進正規・2種の反証対偶、全5定理純粋0公理） -/

/-- π が絶対正規ならば、2 進法（b = 2）および 10 進法（b = 10）の双方で正規である（純粋0公理） -/
theorem abs_normal_implies_binary_and_decimal_normal (S : PiNormalitySpec)
    (hAbs : KUTPiAbsolutelyNormalProp S) :
    S.IsNormalInBase 2 ∧ S.IsNormalInBase 10 :=
  ⟨hAbs 2 (le_refl 2), hAbs 10 (by decide)⟩

/-- π が絶対正規ならば、すべての基数 b ≥ 2 で単純正規（各数字が一様出現）である（純粋0公理） -/
theorem abs_normal_implies_simply_normal_all_bases (S : PiNormalitySpec)
    (hAbs : KUTPiAbsolutelyNormalProp S) {b : ℕ} (hb : 2 ≤ b) :
    S.IsSimplyNormalInBase b :=
  S.normal_implies_simply_normal b hb (hAbs b hb)

/-- Maxfield 定理の具体適用（BBP 公式と 16 進展開の接続）：2 進正規ならば 16 進（2^4）正規である（純粋0公理） -/
theorem binary_normal_implies_hex_normal (S : PiNormalitySpec)
    (hBin : S.IsNormalInBase 2) :
    S.IsNormalInBase 16 :=
  S.maxfield_power_base 2 4 (le_refl 2) (by decide) hBin

/-- 反証対偶1：ある基数 b ≥ 2 で単純正規性すら破綻すれば π の絶対正規性予想は偽である（純粋0公理） -/
theorem non_simply_normal_base_refutes_abs_normal (S : PiNormalitySpec) {b : ℕ}
    (hb : 2 ≤ b) (hNotSN : ¬ S.IsSimplyNormalInBase b) :
    ¬ KUTPiAbsolutelyNormalProp S :=
  fun hAbs => hNotSN (S.normal_implies_simply_normal b hb (hAbs b hb))

/-- 反証対偶2：ある基数 b ≥ 2（例：b = 10）で非正規であれば π の絶対正規性予想は偽である（純粋0公理） -/
theorem non_normal_base_refutes_abs_normal (S : PiNormalitySpec) {b : ℕ}
    (hb : 2 ≤ b) (hNotN : ¬ S.IsNormalInBase b) :
    ¬ KUTPiAbsolutelyNormalProp S :=
  fun hAbs => hNotN (hAbs b hb)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms abs_normal_implies_binary_and_decimal_normal
#print axioms abs_normal_implies_simply_normal_all_bases
#print axioms binary_normal_implies_hex_normal
#print axioms non_simply_normal_base_refutes_abs_normal
#print axioms non_normal_base_refutes_abs_normal

end KUT.Math400.ID058
