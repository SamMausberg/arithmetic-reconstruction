import Arithmetic.Arrangements.ExactSequences.VirtualBlock
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
The additive monoid of isomorphism classes of three-arrow quiver
representations. No cancellation or decomposition theorem is needed.
-/
noncomputable section
namespace Orbit
variable {K : Type} [Field K]

structure Rep (K : Type) [Field K] where
  S : Type
  T : Type
  [asrc : AddCommGroup S]
  [atgt : AddCommGroup T]
  [msrc : Module K S]
  [mtgt : Module K T]
  [fsrc : Module.Finite K S]
  [ftgt : Module.Finite K T]
  arrow : Fin 3 → S →ₗ[K] T

attribute [instance] Rep.asrc Rep.atgt Rep.msrc Rep.mtgt Rep.fsrc Rep.ftgt

namespace Rep
variable (A B C : Rep K)

def Iso : Prop :=
  ∃ (s : A.S ≃ₗ[K] B.S) (t : A.T ≃ₗ[K] B.T),
    ∀ i x, t (A.arrow i x) = B.arrow i (s x)

theorem refl : A.Iso A := ⟨LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _ _ => rfl⟩

variable {A B C}

theorem Iso.symm (h : A.Iso B) : B.Iso A := by
  obtain ⟨s,t,he⟩ := h
  refine ⟨s.symm,t.symm,fun i x => ?_⟩
  apply t.injective
  rw [t.apply_symm_apply, he, s.apply_symm_apply]

theorem Iso.trans (h : A.Iso B) (k : B.Iso C) : A.Iso C := by
  obtain ⟨s,t,he⟩ := h
  obtain ⟨u,v,hf⟩ := k
  exact ⟨s.trans u,t.trans v,fun i x => by simp only [LinearEquiv.trans_apply,he,hf]⟩

def both (A B : Rep K) : Rep K where
  S := A.S × B.S
  T := A.T × B.T
  arrow i := (A.arrow i).prodMap (B.arrow i)

theorem Iso.both {D : Rep K} (h : A.Iso B) (k : C.Iso D) : (A.both C).Iso (B.both D) := by
  obtain ⟨s,t,he⟩ := h
  obtain ⟨u,v,hf⟩ := k
  exact ⟨s.prodCongr u,t.prodCongr v,fun i x => Prod.ext (he i x.1) (hf i x.2)⟩

def empty (K : Type) [Field K] : Rep K where
  S := Fin 0 → K
  T := Fin 0 → K
  arrow _ := 0

def dropZero (K X : Type) [Field K] [AddCommGroup X] [Module K X] :
    ((Fin 0 → K) × X) ≃ₗ[K] X where
  toFun p := p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (0,x)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

theorem empty_both (A : Rep K) : ((empty K).both A).Iso A :=
  ⟨dropZero _ _,dropZero _ _,fun _ _ => rfl⟩

theorem comm (A B : Rep K) : (A.both B).Iso (B.both A) :=
  ⟨LinearEquiv.prodComm _ _ _,LinearEquiv.prodComm _ _ _,fun _ _ => rfl⟩

theorem assoc (A B C : Rep K) : ((A.both B).both C).Iso (A.both (B.both C)) :=
  ⟨LinearEquiv.prodAssoc _ _ _ _,LinearEquiv.prodAssoc _ _ _ _,fun _ _ => rfl⟩

def equiv (K : Type) [Field K] : Setoid (Rep K) where
  r := Iso
  iseqv := ⟨refl,fun h => h.symm,fun h k => h.trans k⟩
end Rep

def Cls (K : Type) [Field K] := Quotient (Rep.equiv K)

def cl (A : Rep K) : Cls K := Quotient.mk _ A
theorem cl_eq {A B : Rep K} : cl A = cl B ↔ A.Iso B :=
  ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩

theorem exists_rep (x : Cls K) : ∃ A, cl A = x := Quotient.exists_rep x

instance : Zero (Cls K) := ⟨cl (Rep.empty K)⟩
instance : Add (Cls K) := ⟨Quotient.lift₂ (fun A B => cl (A.both B))
  (fun _ _ _ _ h k => cl_eq.mpr (Rep.Iso.both h k))⟩

theorem cl_both (A B : Rep K) : cl (A.both B) = cl A + cl B := rfl

instance : AddCommMonoid (Cls K) where
  nsmul := nsmulRec
  add_zero x := by
    obtain ⟨A,rfl⟩ := exists_rep x
    exact cl_eq.mpr ((Rep.comm A (Rep.empty K)).trans A.empty_both)
  zero_add x := by
    obtain ⟨A,rfl⟩ := exists_rep x
    exact cl_eq.mpr A.empty_both
  add_comm x y := by
    obtain ⟨A,rfl⟩ := exists_rep x
    obtain ⟨B,rfl⟩ := exists_rep y
    exact cl_eq.mpr (A.comm B)
  add_assoc x y z := by
    obtain ⟨A,rfl⟩ := exists_rep x
    obtain ⟨B,rfl⟩ := exists_rep y
    obtain ⟨C,rfl⟩ := exists_rep z
    exact cl_eq.mpr (A.assoc B C)

end Orbit
