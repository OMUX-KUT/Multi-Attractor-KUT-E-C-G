/-
  File: KUT_NonCollinear_Mn3Sn.lean
  Target: Lean 4.36.0 (pure core, zero external deps, zero simp, default 200k maxHeartbeats)
  Fix: Left-constant Nat.mul in packPlanarKey + beta-redex-free checkPair / preservesMSGOp
-/
namespace KUT.SpinSymmetry.NonCollinear

structure Mat3N12 where
  m00 : Nat
  m01 : Nat
  m02 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m20 : Nat
  m21 : Nat
  m22 : Nat
  deriving DecidableEq, Repr

structure Vec3T12 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

structure SpaceOp12 where
  rot   : Mat3N12
  trans : Vec3T12
  deriving DecidableEq, Repr

structure PlanarSpinSite where
  pos    : Vec3T12
  angle6 : Nat
  deriving DecidableEq, Repr

structure SpinOpO2 where
  reflect : Bool
  shift6  : Nat
  deriving DecidableEq, Repr

structure MSGOpPlanar where
  spaceOp     : SpaceOp12
  spinOp      : SpinOpO2
  preservesSx : Bool
  deriving DecidableEq, Repr

def applySpace (op : SpaceOp12) (v : Vec3T12) : Vec3T12 :=
  { x := (op.rot.m00 * v.x + op.rot.m01 * v.y + op.rot.m02 * v.z + op.trans.x) % 12
    y := (op.rot.m10 * v.x + op.rot.m11 * v.y + op.rot.m12 * v.z + op.trans.y) % 12
    z := (op.rot.m20 * v.x + op.rot.m21 * v.y + op.rot.m22 * v.z + op.trans.z) % 12 }

def applySpin (sop : SpinOpO2) (a : Nat) : Nat :=
  match sop.reflect with
  | false => (a + sop.shift6) % 6
  | true  => (6 - (a % 6) + sop.shift6) % 6

/-- 定数を左辺へ配置し、自由変数に対する Nat.mul の構造再帰展開を防止 -/
def packPlanarKey (v : Vec3T12) (a : Nat) : Nat :=
  6 * (144 * v.x + 12 * v.y + v.z) + (a % 6)

def anyB {α : Type} (p : α → Bool) : List α → Bool
  | []      => false
  | x :: xs => match p x with | true => true | false => anyB p xs

def allB {α : Type} (p : α → Bool) : List α → Bool
  | []      => true
  | x :: xs => match p x with | true => allB p xs | false => false

def preservesSpinConfig (op : SpaceOp12) (sop : SpinOpO2) (sites : List PlanarSpinSite) : Bool :=
  let keys := sites.map (fun s => packPlanarKey s.pos s.angle6)
  allB (fun s =>
    let target := packPlanarKey (applySpace op s.pos) (applySpin sop s.angle6)
    anyB (fun k => Nat.beq k target) keys) sites

def preservesMSGOp (sites : List PlanarSpinSite) (g : MSGOpPlanar) : Bool :=
  preservesSpinConfig g.spaceOp g.spinOp sites

def countAngle (a : Nat) (sites : List PlanarSpinSite) : Nat :=
  match sites with
  | []      => 0
  | s :: ss => (match Nat.beq (s.angle6 % 6) a with | true => 1 | false => 0) + countAngle a ss

def isZeroNetMag120 (sites : List PlanarSpinSite) : Bool :=
  Nat.beq (countAngle 0 sites) (countAngle 2 sites) &&
  Nat.beq (countAngle 2 sites) (countAngle 4 sites) &&
  Nat.beq (countAngle 1 sites) (countAngle 3 sites) &&
  Nat.beq (countAngle 3 sites) (countAngle 5 sites)

def checkPair {α : Type} (cond0 : Bool) (p q : α → Bool) (l : List α) : Bool :=
  cond0 && allB (fun g => p g && q g) l

def checkAHEGenerators (gens : List MSGOpPlanar) (sites : List PlanarSpinSite) : Bool :=
  checkPair (isZeroNetMag120 sites) (preservesMSGOp sites) MSGOpPlanar.preservesSx gens

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem allB_true_mem {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, allB p l = true → x ∈ l → p x = true
  | [], _, _, hMem => nomatch hMem
  | y :: ys, _, hAll, List.Mem.head _ => by
    dsimp only [allB] at hAll
    cases hpy : p y with
    | true => rfl
    | false => rw [hpy] at hAll; cases hAll
  | y :: ys, _, hAll, List.Mem.tail _ hTail => by
    dsimp only [allB] at hAll
    cases hpy : p y with
    | true => rw [hpy] at hAll; exact allB_true_mem hAll hTail
    | false => rw [hpy] at hAll; cases hAll

private theorem checkPair_sound {α : Type}
    (cond0 : Bool) (p q : α → Bool) (l : List α)
    (h : checkPair cond0 p q l = true) :
    cond0 = true ∧ ∀ g ∈ l, p g = true ∧ q g = true := by
  unfold checkPair at h
  have ⟨h0, hAll⟩ := bool_and_true h
  refine ⟨h0, ?_⟩
  intro g hMem
  exact bool_and_true (allB_true_mem (p := fun x => p x && q x) hAll hMem)

/-- 非共線 AHE 許容性ゲートの健全性定理（ベータ簡約ゼロ・既定200kハートビート通過） -/
theorem checkAHEGenerators_sound
    (gens : List MSGOpPlanar) (sites : List PlanarSpinSite)
    (h : checkAHEGenerators gens sites = true) :
    isZeroNetMag120 sites = true ∧
    ∀ g ∈ gens, preservesMSGOp sites g = true ∧ g.preservesSx = true :=
  checkPair_sound (isZeroNetMag120 sites) (preservesMSGOp sites) MSGOpPlanar.preservesSx gens h

/-! ### Mn3Sn (P6_3/mmc, Wyckoff 6h) 具体結晶インスタンス -/

def opInv : SpaceOp12 :=
  { rot := { m00:=11, m01:=0, m02:=0, m10:=0, m11:=11, m12:=0, m20:=0, m21:=0, m22:=11 }
    trans := { x:=0, y:=0, z:=0 } }

def opC3z : SpaceOp12 :=
  { rot := { m00:=0, m01:=11, m02:=0, m10:=1, m11:=11, m12:=0, m20:=0, m21:=0, m22:=1 }
    trans := { x:=0, y:=0, z:=0 } }

def opC2x : SpaceOp12 :=
  { rot := { m00:=1, m01:=11, m02:=0, m10:=0, m11:=11, m12:=0, m20:=0, m21:=0, m22:=11 }
    trans := { x:=0, y:=0, z:=0 } }

def op21z : SpaceOp12 :=
  { rot := { m00:=11, m01:=0, m02:=0, m10:=0, m11:=11, m12:=0, m20:=0, m21:=0, m22:=1 }
    trans := { x:=0, y:=0, z:=6 } }

def mn3snInvTri : List PlanarSpinSite :=
  [ { pos := {x:=2,  y:=4,  z:=3}, angle6 := 0 }
  , { pos := {x:=8,  y:=10, z:=3}, angle6 := 4 }
  , { pos := {x:=2,  y:=10, z:=3}, angle6 := 2 }
  , { pos := {x:=10, y:=8,  z:=9}, angle6 := 0 }
  , { pos := {x:=4,  y:=2,  z:=9}, angle6 := 4 }
  , { pos := {x:=10, y:=2,  z:=9}, angle6 := 2 } ]

def mn3snRegTri : List PlanarSpinSite :=
  [ { pos := {x:=2,  y:=4,  z:=3}, angle6 := 0 }
  , { pos := {x:=8,  y:=10, z:=3}, angle6 := 2 }
  , { pos := {x:=2,  y:=10, z:=3}, angle6 := 4 }
  , { pos := {x:=10, y:=8,  z:=9}, angle6 := 0 }
  , { pos := {x:=4,  y:=2,  z:=9}, angle6 := 2 }
  , { pos := {x:=10, y:=2,  z:=9}, angle6 := 4 } ]

def cmcmAHEGens : List MSGOpPlanar :=
  [ { spaceOp := opInv, spinOp := { reflect := false, shift6 := 0 }, preservesSx := true }
  , { spaceOp := opC2x, spinOp := { reflect := true,  shift6 := 0 }, preservesSx := true }
  , { spaceOp := op21z, spinOp := { reflect := false, shift6 := 0 }, preservesSx := true } ]

theorem mn3sn_invtri_ssg_c3_holds :
    preservesSpinConfig opC3z { reflect := false, shift6 := 4 } mn3snInvTri = true := by decide

theorem mn3sn_invtri_msg_c3_broken :
    preservesSpinConfig opC3z { reflect := false, shift6 := 2 } mn3snInvTri = false := by decide

theorem mn3sn_invtri_cmcm_ahe_allowed :
    checkAHEGenerators cmcmAHEGens mn3snInvTri = true := by decide

theorem mn3sn_regtri_msg_c3_holds :
    preservesSpinConfig opC3z { reflect := false, shift6 := 2 } mn3snRegTri = true := by decide

end KUT.SpinSymmetry.NonCollinear
