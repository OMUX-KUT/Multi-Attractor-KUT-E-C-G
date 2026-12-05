/-
  Module      : KUT.Math400.ID108.MinimalRieselNumberScope
  Version     : v2.9.0 (Phase 14 Continuous Cluster: ID108 Minimal Riesel Number Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID108
  Slug        : minimal-riesel-number-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID108

/-- 2^n mod m の高速剰余計算（Riesel 1956 6素数被覆系の位数・合同類検証用） -/
def pow2Mod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => (2 * pow2Mod n m) % m

/-- 個別素数規則の検証：2^ord2 ≡ 1 (mod p) かつ 509203 · 2^r ≡ 1 (mod p)（すなわち p ∣ 509203 · 2^r - 1） -/
def checkRieselRule (p ord2 r : ℕ) : Bool :=
  (pow2Mod ord2 p == 1) && ((509203 % p * pow2Mod r p) % p == 1)

/-- Riesel (1956) の 6 合同類被覆判定（mod 2, 4, 3, 12, 8, 24 による全 24 剰余類被覆） -/
def rieselCongruenceHit (r : ℕ) : Bool :=
  (r % 2 == 0) || (r % 4 == 1) || (r % 3 == 2) ||
  (r % 12 == 7) || (r % 8 == 7) || (r % 24 == 3)

/-- 6 素数 {3, 5, 7, 13, 17, 241} の乗法位数・合同零点および全 24 剰余類完全被覆の同時判定 -/
def rieselCoveringVerified : Bool :=
  checkRieselRule 3 2 0 && checkRieselRule 5 4 1 && checkRieselRule 7 3 2 &&
  checkRieselRule 13 12 7 && checkRieselRule 17 8 7 && checkRieselRule 241 24 3 &&
  ((List.range 24).all rieselCongruenceHit)

/-- リーゼル数（奇数 k で全 n ≥ 1 に対し k·2^n - 1 が合成数）および Riesel (1956) k = 509203 の契約仕様 -/
structure RieselNumberSpec where
  IsRiesel : ℕ → Prop
  riesel_is_odd : ∀ k : ℕ, IsRiesel k → k % 2 = 1
  /-- Riesel (1956) 定理：509203 はリーゼル数である -/
  riesel_1956 : IsRiesel 509203
  /-- k が非リーゼル奇数であることは、ある n ≥ 1 で k·2^n - 1 が素数となることと同値 -/
  HasRieselPrimeWitness : ℕ → Prop
  not_riesel_iff_prime_witness : ∀ k : ℕ, k % 2 = 1 → (¬ IsRiesel k ↔ HasRieselPrimeWitness k)

/--
  KUT-MATH-400-ID108 検証対象命題：最小リーゼル数予想（k = 509203 が最小、Prop 定義のみ）
  すべてのリーゼル数 k は 509203 ≤ k を満たす。
-/
def KUTMinimalRieselIs509203Prop (S : RieselNumberSpec) : Prop :=
  ∀ k : ℕ, S.IsRiesel k → 509203 ≤ k

/-! ### 無条件・Zero-Sorry 検証定理群（509203奇数確認・Riesel周期24完全被覆カーネル検証・未満非存在同値・素数証人強制・反証対偶） -/

/-- Riesel の 509203 は奇数のリーゼル数である（純粋0公理） -/
theorem riesel_509203_is_odd_riesel (S : RieselNumberSpec) :
    S.IsRiesel 509203 ∧ 509203 % 2 = 1 :=
  ⟨S.riesel_1956, S.riesel_is_odd 509203 S.riesel_1956⟩

/-- Riesel (1956) 6 素数被覆系 {3, 5, 7, 13, 17, 241} の乗法位数・合同零点および全 24 剰余類完全被覆のカーネル検証（純粋0公理） -/
theorem riesel_covering_system_24_verified :
    rieselCoveringVerified = true := by
  decide

/-- 509203 最小性予想は「509203 未満のリーゼル数が存在しない」ことと厳密に同値である -/
theorem minimal_509203_iff_no_smaller_riesel (S : RieselNumberSpec) :
    KUTMinimalRieselIs509203Prop S ↔ (∀ k : ℕ, k < 509203 → ¬ S.IsRiesel k) := by
  constructor
  · intro hMin k hlt hR
    have hge := hMin k hR
    omega
  · intro hNo k hR
    by_cases hlt : k < 509203
    · exact absurd hR (hNo k hlt)
    · omega

/-- 最小リーゼル数予想の下では、509203 未満のすべての奇数 k に対して素数 k·2^n - 1 の証人が存在する -/
theorem minimal_509203_forces_prime_witness_below (S : RieselNumberSpec)
    (hMin : KUTMinimalRieselIs509203Prop S) {k : ℕ} (hOdd : k % 2 = 1) (hlt : k < 509203) :
    S.HasRieselPrimeWitness k :=
  (S.not_riesel_iff_prime_witness k hOdd).mp ((minimal_509203_iff_no_smaller_riesel S).mp hMin k hlt)

/-- 反証対偶：509203 未満のリーゼル数 k（PrimeGrid 残余候補のいずれか）が存在すれば 509203 最小性予想は偽である -/
theorem smaller_riesel_refutes_509203_minimal (S : RieselNumberSpec) {k : ℕ}
    (hlt : k < 509203) (hR : S.IsRiesel k) :
    ¬ KUTMinimalRieselIs509203Prop S := by
  intro hMin
  have hge := hMin k hR
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms riesel_509203_is_odd_riesel
#print axioms riesel_covering_system_24_verified
#print axioms minimal_509203_iff_no_smaller_riesel
#print axioms minimal_509203_forces_prime_witness_below
#print axioms smaller_riesel_refutes_509203_minimal

end KUT.Math400.ID108
