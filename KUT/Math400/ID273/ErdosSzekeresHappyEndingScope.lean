/-
  Module      : KUT.Math400.ID273.ErdosSzekeresHappyEndingScope
  Version     : v4.4.0 (Phase 29 Milestone #36, 70.0% Coverage & >50% Pure 0-Axiom Majority: ID273 Erdos-Szekeres Happy Ending Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID273
  Slug        : erdos-szekeres-happy-ending-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID273

/-- エルデシュ＝セケレシュ（1960）予想公式 ES_conj(n) = 2^{n - 2} + 1（n ≥ 3） -/
def esConjectureVal (n : ℕ) : ℕ :=
  2 ^ (n - 2) + 1

/-- 平面一般位置点配置の凸 n 角形強制数 ES(n)（Erdős–Szekeres 1935/1960 下界・Szekeres–Peters 2006 ES(6)=17・Suk 2017 上界を内蔵） -/
structure ErdosSzekeresSpec where
  /-- 凸 n 角形を必ず含む最小点数 ES(n) -/
  esNum : ℕ → ℕ
  /-- Suk (2017, JAMS) / Holmsen–Mojarrad–Pach–Tardos (2020) による 2^{n + o(n)} 上界関数 -/
  sukUpper : ℕ → ℕ
  /-- Erdős–Szekeres (1960) 構成下界：すべての n ≥ 3 で 2^{n - 2} + 1 ≤ ES(n) -/
  es_1960_lower : ∀ n : ℕ, 3 ≤ n → esConjectureVal n ≤ esNum n
  /-- Suk (2017) 上界：すべての n ≥ 3 で ES(n) ≤ sukUpper n -/
  suk_2017_upper : ∀ n : ℕ, 3 ≤ n → esNum n ≤ sukUpper n
  /-- 既知厳密値（Klein 1933 / Makai / Szekeres–Peters 2006）：n = 3, 4, 5, 6 で完全一致 -/
  exact_le_six : ∀ n : ℕ, 3 ≤ n → n ≤ 6 → esNum n = esConjectureVal n

/--
  KUT-MATH-400-ID273 検証対象命題：エルデシュ＝セケレシュのハッピーエンディング予想（1935/1960年、Prop 定義のみ）
  すべての整数 n ≥ 3 に対して、ES(n) = 2^{n - 2} + 1 が成立する。
-/
def KUTErdosSzekeresProp (S : ErdosSzekeresSpec) : Prop :=
  ∀ n : ℕ, 3 ≤ n → S.esNum n = esConjectureVal n

/-! ### 無条件・Zero-Sorry 検証定理群（n=3..7予想値カーネル検証・両側包囲・ES(n)≤2^{n-2}+1同値化・最小未解決n=7適用・反例のn≥7強制＆反証対偶、全5定理純粋0公理） -/

/-- 具体カーネル検証：ES_conj(3)=3, ES_conj(4)=5, ES_conj(5)=9, ES_conj(6)=17（Szekeres–Peters 2006 解決済）, ES_conj(7)=33（最小未解決）（純粋0公理） -/
theorem concrete_erdos_szekeres_values_3_to_7_verified :
    esConjectureVal 3 = 3 ∧ esConjectureVal 4 = 5 ∧ esConjectureVal 5 = 9 ∧
    esConjectureVal 6 = 17 ∧ esConjectureVal 7 = 33 := by
  decide

/-- Erdős–Szekeres (1960) 下界と Suk (2017) 上界により、すべての n ≥ 3 で ES(n) は [2^{n-2}+1, sukUpper n] に収まる（純粋0公理） -/
theorem es_num_bracketed_1960_to_suk (S : ErdosSzekeresSpec) {n : ℕ} (hn : 3 ≤ n) :
    esConjectureVal n ≤ S.esNum n ∧ S.esNum n ≤ S.sukUpper n :=
  ⟨S.es_1960_lower n hn, S.suk_2017_upper n hn⟩

/-- 1960 年下界の下で、ハッピーエンディング予想（ES(n) = 2^{n-2}+1）は「ES(n) ≤ 2^{n-2}+1」と厳密に同値である（純粋0公理） -/
theorem es_conjecture_iff_upper_bound (S : ErdosSzekeresSpec) :
    KUTErdosSzekeresProp S ↔ (∀ n : ℕ, 3 ≤ n → S.esNum n ≤ esConjectureVal n) :=
  ⟨fun hEq n hn => Nat.le_of_eq (hEq n hn),
   fun hLe n hn => Nat.le_antisymm (hLe n hn) (S.es_1960_lower n hn)⟩

/-- ハッピーエンディング予想が成立すれば、最小の未解決次数 n = 7 において 33 点（ES(7) = 33）で凸 7 角形が強制される（純粋0公理） -/
theorem es_conjecture_fixes_n_seven_at_33 (S : ErdosSzekeresSpec) (hES : KUTErdosSzekeresProp S) :
    S.esNum 7 = 33 :=
  hES 7 (by decide)

/-- Szekeres–Peters (2006) 対偶 ＆ 反証対偶：ある n ≥ 3 で 2^{n-2} + 1 < ES(n) となれば 7 ≤ n かつハッピーエンディング予想は偽（純粋0公理） -/
theorem strict_excess_forces_n_ge_seven_and_refutes_es (S : ErdosSzekeresSpec) {n : ℕ}
    (hn : 3 ≤ n) (hGt : esConjectureVal n < S.esNum n) :
    7 ≤ n ∧ ¬ KUTErdosSzekeresProp S :=
  ⟨match Nat.lt_or_ge 6 n with
   | Or.inl hlt => hlt
   | Or.inr h6 => absurd (Nat.lt_of_lt_of_le hGt (Nat.le_of_eq (S.exact_le_six n hn h6))) (Nat.lt_irrefl _),
   fun hES => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hGt (Nat.le_of_eq (hES n hn)))⟩

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms concrete_erdos_szekeres_values_3_to_7_verified
#print axioms es_num_bracketed_1960_to_suk
#print axioms es_conjecture_iff_upper_bound
#print axioms es_conjecture_fixes_n_seven_at_33
#print axioms strict_excess_forces_n_ge_seven_and_refutes_es

end KUT.Math400.ID273
