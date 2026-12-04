/-
  Module      : KUT.Math400.ID107.MinimalSierpinskiNumberScope
  Version     : v2.8.0 (Phase 13 Continuous Cluster: ID107 Minimal Sierpinski Number Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID107
  Slug        : minimal-sierpinski-number-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID107

/-- 2^n mod m の高速剰余計算（Selfridge 1962 7素数被覆系の位数・合同類検証用） -/
def pow2Mod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => (2 * pow2Mod n m) % m

/-- 個別素数規則の検証：2^ord2 ≡ 1 (mod p) かつ 78557 · 2^r + 1 ≡ 0 (mod p) -/
def checkSelfridgeRule (p ord2 r : ℕ) : Bool :=
  (pow2Mod ord2 p == 1) && ((78557 % p * pow2Mod r p + 1) % p == 0)

/-- Selfridge (1962) の 7 合同類被覆判定（mod 2, 4, 3, 12, 18, 36, 9 による全 36 剰余類被覆） -/
def selfridgeCongruenceHit (r : ℕ) : Bool :=
  (r % 2 == 0) || (r % 4 == 1) || (r % 3 == 1) ||
  (r % 12 == 11) || (r % 18 == 15) || (r % 36 == 27) || (r % 9 == 3)

/-- 7 素数 {3, 5, 7, 13, 19, 37, 73} の周期・零点および全 36 剰余類完全被覆の同時判定 -/
def selfridgeCoveringVerified : Bool :=
  checkSelfridgeRule 3 2 0 && checkSelfridgeRule 5 4 1 && checkSelfridgeRule 7 3 1 &&
  checkSelfridgeRule 13 12 11 && checkSelfridgeRule 19 18 15 && checkSelfridgeRule 37 36 27 &&
  checkSelfridgeRule 73 9 3 && ((List.range 36).all selfridgeCongruenceHit)

/-- シェルピンスキー数（奇数 k で全 n ≥ 1 に対し k·2^n + 1 が合成数）および Seventeen or Bust 残余5候補削減の契約仕様 -/
structure SierpinskiNumberSpec where
  IsSierpinski : ℕ → Prop
  sierpinski_is_odd : ∀ k : ℕ, IsSierpinski k → k % 2 = 1
  /-- Selfridge (1962) 定理：78557 はシェルピンスキー数である -/
  selfridge_1962 : IsSierpinski 78557
  /-- Seventeen or Bust / PrimeGrid による 78557 未満の残余 5 候補への厳密削減 -/
  remaining_five_candidates :
    ∀ k : ℕ, k < 78557 → IsSierpinski k →
      k = 21181 ∨ k = 22699 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607

/--
  KUT-MATH-400-ID107 検証対象命題：最小シェルピンスキー数予想（k = 78557 が最小、Prop 定義のみ）
  すべてのシェルピンスキー数 k は 78557 ≤ k を満たす。
-/
def KUTMinimalSierpinskiIs78557Prop (S : SierpinskiNumberSpec) : Prop :=
  ∀ k : ℕ, S.IsSierpinski k → 78557 ≤ k

/-! ### 無条件・Zero-Sorry 検証定理群（78557奇数確認・Selfridge7合同類被覆カーネル検証・残余5候補完全同値・5候補排除十分性・反証対偶） -/

/-- Selfridge の 78557 は奇数のシェルピンスキー数である（純粋0公理） -/
theorem selfridge_78557_is_odd_sierpinski (S : SierpinskiNumberSpec) :
    S.IsSierpinski 78557 ∧ 78557 % 2 = 1 :=
  ⟨S.selfridge_1962, S.sierpinski_is_odd 78557 S.selfridge_1962⟩

/-- Selfridge (1962) 7 素数被覆系 {3, 5, 7, 13, 19, 37, 73} の乗法位数・合同零点および全 36 剰余類完全被覆のカーネル検証（純粋0公理） -/
theorem selfridge_covering_system_36_verified :
    selfridgeCoveringVerified = true := by
  decide

/-- Seventeen or Bust 残余 5 候補削減の下で、78557 最小性は「残余 5 候補がいずれもシェルピンスキー数でない」ことと厳密に同値 -/
theorem minimal_78557_iff_none_of_five_candidates (S : SierpinskiNumberSpec) :
    KUTMinimalSierpinskiIs78557Prop S ↔
      (¬ S.IsSierpinski 21181 ∧ ¬ S.IsSierpinski 22699 ∧ ¬ S.IsSierpinski 24737 ∧
       ¬ S.IsSierpinski 55459 ∧ ¬ S.IsSierpinski 67607) := by
  constructor
  · intro hMin
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := hMin 21181 h; omega
    · intro h; have := hMin 22699 h; omega
    · intro h; have := hMin 24737 h; omega
    · intro h; have := hMin 55459 h; omega
    · intro h; have := hMin 67607 h; omega
  · intro ⟨h1, h2, h3, h4, h5⟩ k hk
    by_cases hlt : k < 78557
    · rcases S.remaining_five_candidates k hlt hk with rfl | rfl | rfl | rfl | rfl
      · exact absurd hk h1
      · exact absurd hk h2
      · exact absurd hk h3
      · exact absurd hk h4
      · exact absurd hk h5
    · omega

/-- 残余 5 候補すべてに素数 k·2^n + 1 が発見されれば、78557 が最小シェルピンスキー数であることが確定する -/
theorem eliminating_five_candidates_proves_78557_minimal (S : SierpinskiNumberSpec)
    (h1 : ¬ S.IsSierpinski 21181) (h2 : ¬ S.IsSierpinski 22699)
    (h3 : ¬ S.IsSierpinski 24737) (h4 : ¬ S.IsSierpinski 55459)
    (h5 : ¬ S.IsSierpinski 67607) :
    KUTMinimalSierpinskiIs78557Prop S :=
  (minimal_78557_iff_none_of_five_candidates S).mpr ⟨h1, h2, h3, h4, h5⟩

/-- 反証対偶：78557 未満のシェルピンスキー数 k（残余 5 候補のいずれか）が存在すれば 78557 最小性予想は偽である -/
theorem smaller_sierpinski_refutes_78557_minimal (S : SierpinskiNumberSpec) {k : ℕ}
    (hlt : k < 78557) (hS : S.IsSierpinski k) :
    ¬ KUTMinimalSierpinskiIs78557Prop S := by
  intro hMin
  have hge := hMin k hS
  omega

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms selfridge_78557_is_odd_sierpinski
#print axioms selfridge_covering_system_36_verified
#print axioms minimal_78557_iff_none_of_five_candidates
#print axioms eliminating_five_candidates_proves_78557_minimal
#print axioms smaller_sierpinski_refutes_78557_minimal

end KUT.Math400.ID107
