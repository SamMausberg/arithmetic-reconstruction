import Arithmetic.Arrangements.Orbits.OrbitSquare
import Arithmetic.Arrangements.Orbits.OrbitFilter

/-! A principal ideal that is its own annihilator. -/
noncomputable section
namespace Orbit
open LinearMap
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

structure Jet (R : Type) [CommRing R] where
  h : R
  nonzero : h ≠ 0
  ker : ∀ a, h * a = 0 ↔ h ∣ a

namespace Jet
variable (D : Jet R)
def H := Ideal.span {D.h}

theorem self : D.h ∈ D.H := Ideal.mem_span_singleton.mpr (dvd_refl _)

instance ne : Nontrivial D.H :=
  ⟨⟨⟨D.h,D.self⟩,0,fun h => D.nonzero (congrArg (fun y : D.H => (y : R)) h)⟩⟩

instance finite [Module.Finite K R] : Module.Finite K D.H :=
  inferInstanceAs (Module.Finite K (D.H.restrictScalars K))

variable (K : Type) [Field K] [Algebra K R]

def inc : D.H →ₗ[K] R := (D.H.restrictScalars K).subtype

theorem projection : ∃ p : R →ₗ[K] D.H, p ∘ₗ D.inc K = LinearMap.id :=
  (D.inc K).exists_leftInverse_of_injective (ker_eq_bot.mpr Subtype.val_injective)

def proj := Classical.choose (D.projection K)

theorem proj_inc (x) : D.proj K (D.inc K x) = x :=
  LinearMap.congr_fun (Classical.choose_spec (D.projection K)) x

variable {I : Type}
def times : (I → R) →ₗ[K] I → R := D.h • LinearMap.id

theorem inc_iff (x : I → R) :
    (∃ y, (D.inc K).compLeft I y = x) ↔ ∀ i, D.h ∣ x i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact Ideal.mem_span_singleton.mp (y i).property
  · intro hx
    exact ⟨fun i => ⟨_,Ideal.mem_span_singleton.mpr (hx i)⟩,rfl⟩

theorem ker_iff (x : I → R) : D.times K x = 0 ↔ ∃ y, (D.inc K).compLeft I y = x := by
  rw [D.inc_iff,funext_iff]
  exact forall_congr' fun i => D.ker (x i)

theorem image_iff (x : I → R) :
    (∃ y, D.times K y = x) ↔ ∃ y, (D.inc K).compLeft I y = x := by
  rw [D.inc_iff]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y i,rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y,funext fun i => (hy i).symm⟩

variable [Fintype I] [DecidableEq I]

def factor (F G : Matrix I I R) (fg : F * G = D.h • (1 : Matrix I I R))
    (gf : G * F = D.h • (1 : Matrix I I R)) :
    Factor K (I → R) (I → D.H) where
  i := (D.inc K).compLeft I
  r := (D.proj K).compLeft I
  h := D.times K
  f := act K R F
  g := act K R G
  ri y := funext fun i => D.proj_inc K (y i)
  kernel := D.ker_iff K
  image := D.image_iff K
  fg x := by
    change F.mulVec (G.mulVec x) = D.h • x
    rw [Matrix.mulVec_mulVec,fg,Matrix.smul_mulVec,Matrix.one_mulVec]
  gf x := by
    change G.mulVec (F.mulVec x) = D.h • x
    rw [Matrix.mulVec_mulVec,gf,Matrix.smul_mulVec,Matrix.one_mulVec]

end Jet
end Orbit
