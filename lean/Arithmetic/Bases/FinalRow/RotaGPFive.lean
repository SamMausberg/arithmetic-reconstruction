import Arithmetic.Bases.FinalRow.RotaGPBlocks
import Arithmetic.Bases.FinalRow.RotaFieldBridge

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-!
# Universal four-row prefixes from two general-position blocks

Each of four rows consists of a pair and a triple. Assume that among
the eight labels in the first block every five are independent, and
likewise among the twelve labels in the second block. The two blocks
can be ordered separately to give a single prefix that completes with
every fifth basis. No assumption crosses the block boundary.
-/

set_option maxRecDepth 6000

def labels (U V X Y : Mat K) (i : Row) (j : Idx) : Vec K :=
  column (![U,V,X,Y] i) j

def low (b : Bool) : Idx := if b then 1 else 0

def high (a : Fin 3) : Idx := ⟨a.val + 2, by omega⟩

def GeneralBlocks (U V X Y : Mat K) (order : Row → Perm) : Prop :=
  General (fun i b ↦ labels U V X Y i (order i (low b))) ∧
  General (fun i a ↦ labels U V X Y i (order i (high a)))

private def design (b : Bool) (a : Fin 3) (c : Bool) : Idx → Idx :=
  ![low b,low (!b),high (rest a c),high (rest a (!c)),high a]

private lemma design_bij : ∀ b a c, Function.Bijective (design b a c) := by
  decide +kernel

private def scheme (b : Bool) (a : Fin 3) (c : Bool) : Perm :=
  Equiv.ofBijective (design b a c) (design_bij b a c)

variable {U V X Y Z : Mat K} {order : Row → Perm}

theorem block_prefix (h : GeneralBlocks U V X Y order) : Prefix U V X Y := by
  let a := fun i b ↦ labels U V X Y i (order i (low b))
  let m := fun i b ↦ labels U V X Y i (order i (high b))
  obtain ⟨s,t,u,ht⟩ := blocks h.1 h.2
  let p (i : Row) := (scheme (s i) (t i) (u i)).trans (order i)
  refine ⟨p 0,p 1,p 2,p 3,?_⟩
  have he : trial U V X Y (p 0) (p 1) (p 2) (p 3) =
      Matrix.of ![normals a s,normals a (opp s),normals (residual m t) u,
        normals (residual m t) (opp u),normals m t] := by
    ext i j
    fin_cases i <;> rfl
  rw [he]
  exact ht

theorem general_prefix (h : General (labels U V X Y)) : Prefix U V X Y := by
  apply block_prefix (order:=fun _ ↦ Equiv.refl _)
  exact ⟨h.restrict (fun _ ↦ low) (fun _ ↦ (show Function.Injective low by decide +kernel)),
    h.restrict (fun _ ↦ high) (fun _ ↦ (show Function.Injective high by decide +kernel))⟩

theorem block_placement (h : GeneralBlocks U V X Y order) (hz : Z.det ≠ 0) :
    Arranged U V X Y Z :=
  (block_prefix h).complete hz

theorem general_placement (h : General (labels U V X Y)) (hz : Z.det ≠ 0) :
    Arranged U V X Y Z :=
  (general_prefix h).complete hz

end Rota.Field5.GP
