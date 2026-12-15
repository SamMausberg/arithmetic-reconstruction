import Arithmetic.Arrangements.Orbits.OrbitFactor

/-!
Naturality of the finite-length construction. All four horizontal
arrows are included to distinguish the family origin the constant member.
-/
noncomputable section
namespace Orbit
open Virtual
variable {K X Y X' Y' : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup X'] [Module K X']
  [AddCommGroup Y'] [Module K Y']

structure Square (A : Factor K X Y) (B : Factor K X' Y') where
  c : X →ₗ[K] X'
  d : X →ₗ[K] X'
  left : Y →ₗ[K] Y'
  right : Y →ₗ[K] Y'
  f : ∀ x, B.f (c x) = d (A.f x)
  g : ∀ x, B.g (d x) = c (A.g x)
  retract : ∀ x, B.r (c x) = left (A.r x)
  inclusion : ∀ y, B.i (right y) = d (A.i y)

namespace Square
variable {A : Factor K X Y} {B : Factor K X' Y'} (F : Square A B)

theorem h (x : X) : B.h (F.c x) = F.c (A.h x) := by
  rw [←B.gf,F.f,F.g,A.gf]

def E : A.E →ₗ[K] B.E :=
  (F.c ∘ₗ A.E.subtype).codRestrict _ (fun x => by
    obtain ⟨w,hw⟩ := x.property
    exact ⟨F.d w,(F.g w).trans (congrArg F.c hw)⟩)

def L : A.L →ₗ[K] B.L :=
  (F.c ∘ₗ A.L.subtype).codRestrict _ (fun x => by
    obtain ⟨w,hw⟩ := x.property
    refine ⟨F.d w,?_⟩
    change B.h (B.g (F.d w)) = F.c x.val
    rw [F.g,F.h]
    exact congrArg F.c hw)

theorem commute (x : A.E) : B.proj (F.E x) = F.right (A.proj x) := by
  apply B.i_inj
  rw [B.i_proj,F.inclusion,A.i_proj]
  exact F.f _

theorem split (x : A.E) :
    B.equiv (F.E x) = F.L.prodMap F.left (A.equiv x) :=
  Prod.ext (Subtype.ext (F.h _)) (F.retract _)

variable [Module.Finite K X] [Module.Finite K X'] [Module.Finite K Y] [Module.Finite K Y']
  (T : Fin 3 → Square A B)

def middle : Rep K where
  S := A.E
  T := B.E
  arrow i := (T i).E

def kernel : Rep K where
  S := A.L
  T := B.L
  arrow i := (T i).L

def origin : Rep K where
  S := Y
  T := Y'
  arrow i := (T i).left

def dest : Rep K where
  S := Y
  T := Y'
  arrow i := (T i).right

def sequence : Extn (kernel T) (middle T) (dest T) where
  s := A.incl
  t := B.incl
  j := A.proj
  p := B.proj
  source := A.short
  target := B.short
  left _ _ := rfl
  right i x := (T i).commute x

theorem pre : Pre (cl (origin T)) (cl (dest T)) := by
  refine Pre.step (sequence T) ?_
  rw [←cl_both,cl_eq]
  exact ⟨A.equiv,B.equiv,fun i x => (T i).split x⟩

end Square
end Orbit
