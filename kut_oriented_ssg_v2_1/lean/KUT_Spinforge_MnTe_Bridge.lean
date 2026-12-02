/-
  File: KUT_ConcreteSSG_Reflection.lean
  Target: Lean 4.36.0 (pure core, zero external deps, zero simp, complete proofs)
  Speedup: Pure Nat (mod 12) + packed Nat keys + Nat.beq -> 100% C++ GMP reduce_nat
-/

namespace KUT.SpinSymmetry.Concrete

/-- 3x3 回転行列（Z/12Z 非負表現: 0 -> 0, 1 -> +1, 11 -> -1 mod 12） -/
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

structure MagSite12 where
  pos    : Vec3T12
  spinUp : Bool
  deriving DecidableEq, Repr

def matId : Mat3N12 :=
  { m00 := 1, m01 := 0, m02 := 0
    m10 := 0, m11 := 1, m12 := 0
    m20 := 0, m21 := 0, m22 := 1 }

def matInv : Mat3N12 :=
  { m00 := 11, m01 := 0,  m02 := 0
    m10 := 0,  m11 := 11, m12 := 0
    m20 := 0,  m21 := 0,  m22 := 11 }

/-- 正方晶 C4z: (x, y, z) -> (-y, x, z) mod 12 -/
def matC4z : Mat3N12 :=
  { m00 := 0, m01 := 11, m02 := 0
    m10 := 1, m11 := 0,  m12 := 0
    m20 := 0, m21 := 0,  m22 := 1 }

/-- 六方晶 C6z: (x, y, z) -> (x - y, x, z) mod 12 -/
def matC6z : Mat3N12 :=
  { m00 := 1, m01 := 11, m02 := 0
    m10 := 1, m11 := 0,  m12 := 0
    m20 := 0, m21 := 0,  m22 := 1 }

def packKey (v : Vec3T12) (spinUp : Bool) : Nat :=
  (v.x * 144 + v.y * 12 + v.z) * 2 + (match spinUp with | true => 1 | false => 0)

def applyOp (op : SpaceOp12) (v : Vec3T12) : Vec3T12 :=
  let rx := (op.rot.m00 * v.x + op.rot.m01 * v.y + op.rot.m02 * v.z + op.trans.x) % 12
  let ry := (op.rot.m10 * v.x + op.rot.m11 * v.y + op.rot.m12 * v.z + op.trans.y) % 12
  let rz := (op.rot.m20 * v.x + op.rot.m21 * v.y + op.rot.m22 * v.z + op.trans.z) % 12
  { x := rx, y := ry, z := rz }

def anyB {α : Type} (p : α → Bool) : List α → Bool
  | []      => false
  | x :: xs =>
    match p x with
    | true  => true
    | false => anyB p xs

def allB {α : Type} (p : α → Bool) : List α → Bool
  | []      => true
  | x :: xs =>
    match p x with
    | true  => allB p xs
    | false => false

def isIdentityRot (m : Mat3N12) : Bool := decide (m = matId)
def isInversionRot (m : Mat3N12) : Bool := decide (m = matInv)

def isSpinFlipOnSites (op : SpaceOp12) (sites : List MagSite12) : Bool :=
  let keys := sites.map (fun s => packKey s.pos s.spinUp)
  allB (fun s =>
    let target := packKey (applyOp op s.pos) (!s.spinUp)
    anyB (fun k => Nat.beq k target) keys) sites

def checkAltermagnetList (ops : List SpaceOp12) (sites : List MagSite12) : Bool :=
  let hasId  := anyB (fun op => isIdentityRot op.rot && isSpinFlipOnSites op sites) ops
  let hasInv := anyB (fun op => isInversionRot op.rot && isSpinFlipOnSites op sites) ops
  let hasRot := anyB (fun op => !isIdentityRot op.rot && !isInversionRot op.rot && isSpinFlipOnSites op sites) ops
  (!hasId) && (!hasInv) && hasRot

/-! ### simp 非依存の完全自己完結証明核 -/

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem anyB_true_of_mem {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l → p x = true → anyB p l = true
  | [], _, h, _ => nomatch h
  | _ :: ys, _, List.Mem.head _, hp => by
    dsimp only [anyB]
    rw [hp]
  | y :: ys, _, List.Mem.tail _ htail, hp => by
    dsimp only [anyB]
    cases hpy : p y with
    | true => rfl
    | false => exact anyB_true_of_mem htail hp

private theorem exists_of_anyB_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, anyB p l = true → ∃ x, x ∈ l ∧ p x = true
  | [], h => by cases h
  | y :: ys, h => by
    dsimp only [anyB] at h
    revert h
    cases hpy : p y with
    | true =>
      intro _
      exact ⟨y, List.Mem.head ys, hpy⟩
    | false =>
      intro h
      have ⟨x, hx, hpx⟩ := exists_of_anyB_true h
      exact ⟨x, List.Mem.tail y hx, hpx⟩

/-- 計算反射の健全性定理（Lean 4.36.0・simp不使用・完全閉包） -/
theorem checkAltermagnetList_sound
    (ops : List SpaceOp12) (sites : List MagSite12)
    (h : checkAltermagnetList ops sites = true) :
    (∀ op ∈ ops, isSpinFlipOnSites op sites = true → op.rot ≠ matId) ∧
    (∀ op ∈ ops, isSpinFlipOnSites op sites = true → op.rot ≠ matInv) ∧
    (∃ op ∈ ops, isSpinFlipOnSites op sites = true ∧ op.rot ≠ matId ∧ op.rot ≠ matInv) := by
  unfold checkAltermagnetList at h
  dsimp only at h
  have ⟨hLeft, hHasRot⟩ := bool_and_true h
  have ⟨hNotId, hNotInv⟩ := bool_and_true hLeft
  have hNoId  := bool_not_true hNotId
  have hNoInv := bool_not_true hNotInv
  refine ⟨?_, ?_, ?_⟩
  · intro op hMem hFlip hEq
    have hp : (isIdentityRot op.rot && isSpinFlipOnSites op sites) = true := by
      rw [hFlip, hEq]
      decide
    have hAny : anyB (fun o => isIdentityRot o.rot && isSpinFlipOnSites o sites) ops = true :=
      anyB_true_of_mem (p := fun o => isIdentityRot o.rot && isSpinFlipOnSites o sites) hMem hp
    rw [hNoId] at hAny
    cases hAny
  · intro op hMem hFlip hEq
    have hp : (isInversionRot op.rot && isSpinFlipOnSites op sites) = true := by
      rw [hFlip, hEq]
      decide
    have hAny : anyB (fun o => isInversionRot o.rot && isSpinFlipOnSites o sites) ops = true :=
      anyB_true_of_mem (p := fun o => isInversionRot o.rot && isSpinFlipOnSites o sites) hMem hp
    rw [hNoInv] at hAny
    cases hAny
  · have ⟨op, hMem, hCond⟩ := exists_of_anyB_true hHasRot
    have ⟨hRots, hFlip⟩ := bool_and_true hCond
    have ⟨hNotIdOp, hNotInvOp⟩ := bool_and_true hRots
    have hFId  := bool_not_true hNotIdOp
    have hFInv := bool_not_true hNotInvOp
    refine ⟨op, hMem, hFlip, ?_, ?_⟩
    · intro hEq
      have hT : isIdentityRot op.rot = true := by
        rw [hEq]
        decide
      rw [hFId] at hT
      cases hT
    · intro hEq
      have hT : isInversionRot op.rot = true := by
        rw [hEq]
        decide
      rw [hFInv] at hT
      cases hT

/-! ### 基準3結晶の形式証明 -/

def ruo2Sites : List MagSite12 :=
  [{ pos := { x := 0, y := 0, z := 0 }, spinUp := true }
  ,{ pos := { x := 6, y := 6, z := 6 }, spinUp := false }]
def ruo2Ops : List SpaceOp12 :=
  [ { rot := matId,  trans := { x := 0, y := 0, z := 0 } }
  , { rot := matInv, trans := { x := 0, y := 0, z := 0 } }
  , { rot := matC4z, trans := { x := 6, y := 6, z := 6 } } ]
theorem ruo2_verified : checkAltermagnetList ruo2Ops ruo2Sites = true := by decide

def mnteSites : List MagSite12 :=
  [{ pos := { x := 0, y := 0, z := 0 }, spinUp := true }
  ,{ pos := { x := 0, y := 0, z := 6 }, spinUp := false }]
def mnteOps : List SpaceOp12 :=
  [ { rot := matId,  trans := { x := 0, y := 0, z := 0 } }
  , { rot := matInv, trans := { x := 0, y := 0, z := 0 } }
  , { rot := matC6z, trans := { x := 0, y := 0, z := 6 } } ]
theorem mnte_verified : checkAltermagnetList mnteOps mnteSites = true := by decide

def cumnasSites : List MagSite12 :=
  [{ pos := { x := 3, y := 3, z := 4 }, spinUp := true }
  ,{ pos := { x := 9, y := 9, z := 8 }, spinUp := false }]
def cumnasOps : List SpaceOp12 :=
  [ { rot := matId,  trans := { x := 0, y := 0, z := 0 } }
  , { rot := matInv, trans := { x := 0, y := 0, z := 0 } } ]
theorem cumnas_rejected : checkAltermagnetList cumnasOps cumnasSites = false := by decide

/-! ### 48操作（立方晶 O_h 全48元）× 16磁性サイト：通常判定＋全48操作強制走査ベンチマーク -/

def mkSignedPerm (s0 s1 s2 : Nat) (p : Nat) : Mat3N12 :=
  match p with
  | 0 => { m00 := s0, m01 := 0,  m02 := 0,  m10 := 0,  m11 := s1, m12 := 0,  m20 := 0,  m21 := 0,  m22 := s2 }
  | 1 => { m00 := s0, m01 := 0,  m02 := 0,  m10 := 0,  m11 := 0,  m12 := s1, m20 := 0,  m21 := s2, m22 := 0  }
  | 2 => { m00 := 0,  m01 := s0, m02 := 0,  m10 := s1, m11 := 0,  m12 := 0,  m20 := 0,  m21 := 0,  m22 := s2 }
  | 3 => { m00 := 0,  m01 := s0, m02 := 0,  m10 := 0,  m11 := 0,  m12 := s1, m20 := s2, m21 := 0,  m22 := 0  }
  | 4 => { m00 := 0,  m01 := 0,  m02 := s0, m10 := s1, m11 := 0,  m12 := 0,  m20 := 0,  m21 := s2, m22 := 0  }
  | _ => { m00 := 0,  m01 := 0,  m02 := s0, m10 := 0,  m11 := s1, m12 := 0,  m20 := s2, m21 := 0,  m22 := 0  }

def signs8 : List (Nat × Nat × Nat) :=
  [(1,1,1), (1,1,11), (1,11,1), (1,11,11), (11,1,1), (11,1,11), (11,11,1), (11,11,11)]

def oh48Ops : List SpaceOp12 :=
  signs8.flatMap fun (s0, s1, s2) =>
    [0, 1, 2, 3, 4, 5].map fun p =>
      { rot := mkSignedPerm s0 s1 s2 p, trans := { x := 0, y := 0, z := 0 } }

theorem oh48_order_verified : oh48Ops.length = 48 := by decide

def sites16_full : List MagSite12 :=
  [ { pos := {x:=1,y:=1,z:=1},   spinUp := true  }, { pos := {x:=1,y:=1,z:=11},  spinUp := false }
  , { pos := {x:=1,y:=11,z:=1},  spinUp := false }, { pos := {x:=1,y:=11,z:=11}, spinUp := true  }
  , { pos := {x:=11,y:=1,z:=1},  spinUp := false }, { pos := {x:=11,y:=1,z:=11}, spinUp := true  }
  , { pos := {x:=11,y:=11,z:=1}, spinUp := true  }, { pos := {x:=11,y:=11,z:=11},spinUp := false }
  , { pos := {x:=3,y:=3,z:=3},   spinUp := true  }, { pos := {x:=3,y:=3,z:=9},   spinUp := false }
  , { pos := {x:=3,y:=9,z:=3},   spinUp := false }, { pos := {x:=3,y:=9,z:=9},   spinUp := true  }
  , { pos := {x:=9,y:=3,z:=3},   spinUp := false }, { pos := {x:=9,y:=3,z:=9},   spinUp := true  }
  , { pos := {x:=9,y:=9,z:=3},   spinUp := true  }, { pos := {x:=9,y:=9,z:=9},   spinUp := false } ]

def countFlips (ops : List SpaceOp12) (sites : List MagSite12) : Nat :=
  match ops with
  | [] => 0
  | op :: rest =>
    (match isSpinFlipOnSites op sites with | true => 1 | false => 0) + countFlips rest sites

/-- ベンチマークA: PT Veto による高速棄却判定 -/
theorem oh48_sites16_pt_benchmark :
    checkAltermagnetList oh48Ops sites16_full = false := by decide

/-- ベンチマークB: 全48操作×16サイトの強制完全走査（反転操作24個を厳密計数） -/
theorem oh48_sites16_fullscan_24flips :
    countFlips oh48Ops sites16_full = 24 := by decide

end KUT.SpinSymmetry.Concrete

-- Auto-generated E2E Bridge Proof from spinforge.testing.load_prim_MnTe (24 ops)
namespace KUT.SpinSymmetry.SpinforgeBridge
open KUT.SpinSymmetry.Concrete

def sfMnTeOps : List SpaceOp12 := [
  { rot := { m00 := 1, m01 := 0, m02 := 0, m10 := 0, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 11, m01 := 0, m02 := 0, m10 := 0, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 1, m01 := 11, m02 := 0, m10 := 1, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 11, m01 := 1, m02 := 0, m10 := 11, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 0, m01 := 11, m02 := 0, m10 := 1, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 0, m01 := 1, m02 := 0, m10 := 11, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 11, m01 := 0, m02 := 0, m10 := 0, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 1, m01 := 0, m02 := 0, m10 := 0, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 11, m01 := 1, m02 := 0, m10 := 11, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 1, m01 := 11, m02 := 0, m10 := 1, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 0, m01 := 1, m02 := 0, m10 := 11, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 0, m01 := 11, m02 := 0, m10 := 1, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 0, m01 := 11, m02 := 0, m10 := 11, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 0, m01 := 1, m02 := 0, m10 := 1, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 11, m01 := 0, m02 := 0, m10 := 11, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 1, m01 := 0, m02 := 0, m10 := 1, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 11, m01 := 1, m02 := 0, m10 := 0, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 1, m01 := 11, m02 := 0, m10 := 0, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 0, m01 := 1, m02 := 0, m10 := 1, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 0, m01 := 11, m02 := 0, m10 := 11, m11 := 0, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 1, m01 := 0, m02 := 0, m10 := 1, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 11, m01 := 0, m02 := 0, m10 := 11, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 6 } },
  { rot := { m00 := 1, m01 := 11, m02 := 0, m10 := 0, m11 := 11, m12 := 0, m20 := 0, m21 := 0, m22 := 11 }, trans := { x := 0, y := 0, z := 0 } },
  { rot := { m00 := 11, m01 := 1, m02 := 0, m10 := 0, m11 := 1, m12 := 0, m20 := 0, m21 := 0, m22 := 1 }, trans := { x := 0, y := 0, z := 0 } }
]

def sfMnTeSites : List MagSite12 := [
  { pos := { x := 0, y := 0, z := 0 }, spinUp := true },
  { pos := { x := 0, y := 0, z := 6 }, spinUp := false }
]

theorem spinforge_mnte_all_ops_verified :
    checkAltermagnetList sfMnTeOps sfMnTeSites = true := by decide

end KUT.SpinSymmetry.SpinforgeBridge
