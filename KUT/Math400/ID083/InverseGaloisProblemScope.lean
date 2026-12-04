/-
  Module      : KUT.Math400.ID083.InverseGaloisProblemScope
  Version     : v2.2.0 (Cross-Domain Frontier [Galois Theory & Algebra]: ID083 Inverse Galois Problem, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID083
  Slug        : inverse-galois-problem
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Data.Nat.Basic

namespace KUT.Math400.ID083

/-- 有限群の同型類と ℚ 上のガロア拡大による実現可能性の契約仕様（Shafarevich 1954 可解群定理を内蔵） -/
structure InverseGaloisQSpec where
  FiniteGroup : Type
  IsIso : FiniteGroup → FiniteGroup → Prop
  iso_refl : ∀ G : FiniteGroup, IsIso G G
  iso_symm : ∀ {G H : FiniteGroup}, IsIso G H → IsIso H G
  iso_trans : ∀ {G H K : FiniteGroup}, IsIso G H → IsIso H K → IsIso G K
  /-- 有限群 G が ℚ 上のあるガロア拡大 K / ℚ のガロア群 Gal(K / ℚ) として実現される述語 -/
  IsRealizableOverQ : FiniteGroup → Prop
  realizable_iso : ∀ {G H : FiniteGroup}, IsIso G H → IsRealizableOverQ G → IsRealizableOverQ H
  /-- 可解群述語と Shafarevich (1954) 定理：すべての有限可解群は ℚ 上で実現可能 -/
  IsSolvable : FiniteGroup → Prop
  shafarevich_solvable_realizable : ∀ G : FiniteGroup, IsSolvable G → IsRealizableOverQ G
  /-- 有限アーベル群述語（Kronecker–Weber / 巡回拡大）：すべてのアーベル群は可解群 -/
  IsAbelian : FiniteGroup → Prop
  abelian_is_solvable : ∀ G : FiniteGroup, IsAbelian G → IsSolvable G

/--
  KUT-MATH-400-ID083 検証対象命題：ℚ 上の逆ガロア問題（Prop 定義のみ。公理化しない）
  すべての有限群 G は ℚ 上のある有限ガロア拡大のガロア群として実現される。
-/
def KUTInverseGaloisOverQProp (S : InverseGaloisQSpec) : Prop :=
  ∀ G : S.FiniteGroup, S.IsRealizableOverQ G

/-! ### 無条件・Zero-Sorry 検証定理群（アーベル群実現・非実現群の非可解性・同型閉性・反証対偶2種） -/

/-- Shafarevich 定理とアーベル群の可解性より、すべての有限アーベル群は ℚ 上のガロア群として実現される（純粋0公理） -/
theorem abelian_group_realizable_over_q (S : InverseGaloisQSpec) {G : S.FiniteGroup}
    (hAb : S.IsAbelian G) :
    S.IsRealizableOverQ G :=
  S.shafarevich_solvable_realizable G (S.abelian_is_solvable G hAb)

/-- Shafarevich 対偶：もし ℚ 上で実現不能な有限群（逆ガロア問題の反例）が存在するなら、それは必ず非可解群である（純粋0公理） -/
theorem unrealizable_group_must_be_nonsolvable (S : InverseGaloisQSpec) {G : S.FiniteGroup}
    (hNo : ¬ S.IsRealizableOverQ G) :
    ¬ S.IsSolvable G :=
  fun hSolv => hNo (S.shafarevich_solvable_realizable G hSolv)

/-- 実現可能性は群同型のもとで双方向に保存される（純粋0公理） -/
theorem realizable_iff_of_iso (S : InverseGaloisQSpec) {G H : S.FiniteGroup}
    (hIso : S.IsIso G H) :
    S.IsRealizableOverQ G ↔ S.IsRealizableOverQ H :=
  ⟨S.realizable_iso hIso, S.realizable_iso (S.iso_symm hIso)⟩

/-- 逆ガロア問題が成立すれば、有限非可解群（例：M_23 のような散在単純群候補を含む）もすべて ℚ 上で実現される（純粋0公理） -/
theorem igp_implies_nonsolvable_realizable (S : InverseGaloisQSpec)
    (hIGP : KUTInverseGaloisOverQProp S) {G : S.FiniteGroup} (_hNonSolv : ¬ S.IsSolvable G) :
    S.IsRealizableOverQ G :=
  hIGP G

/-- 反証対偶：ℚ 上のガロア群として実現不能な有限群が1つでも存在すれば逆ガロア問題は偽である（純粋0公理） -/
theorem unrealizable_finite_group_refutes_igp (S : InverseGaloisQSpec) {G : S.FiniteGroup}
    (hNo : ¬ S.IsRealizableOverQ G) :
    ¬ KUTInverseGaloisOverQProp S :=
  fun hIGP => hNo (hIGP G)

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms abelian_group_realizable_over_q
#print axioms unrealizable_group_must_be_nonsolvable
#print axioms realizable_iff_of_iso
#print axioms igp_implies_nonsolvable_realizable
#print axioms unrealizable_finite_group_refutes_igp

end KUT.Math400.ID083
