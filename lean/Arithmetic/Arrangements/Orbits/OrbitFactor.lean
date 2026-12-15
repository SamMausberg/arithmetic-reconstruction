import Arithmetic.Arrangements.Orbits.OrbitRelation

/-!
A linear factorization of a square-zero map. The retraction is used
only on the constant side. In particular it need not be linear over
the auxiliary local algebra.
-/
noncomputable section
namespace Orbit
open LinearMap
variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

structure Factor (K X Y : Type) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] where
  i : Y →ₗ[K] X
  r : X →ₗ[K] Y
  h : X →ₗ[K] X
  f : X →ₗ[K] X
  g : X →ₗ[K] X
  ri : ∀ y, r (i y) = y
  kernel : ∀ x, h x = 0 ↔ ∃ y, i y = x
  image : ∀ x, (∃ z, h z = x) ↔ ∃ y, i y = x
  fg : ∀ x, f (g x) = h x
  gf : ∀ x, g (f x) = h x

namespace Factor
variable (A : Factor K X Y)

def E := LinearMap.range A.g
def L := LinearMap.range (A.h ∘ₗ A.g)

theorem i_inj : Function.Injective A.i := Function.LeftInverse.injective A.ri
theorem h_i (y : Y) : A.h (A.i y) = 0 := (A.kernel _).mpr ⟨y,rfl⟩

theorem g_h (x : X) : A.g (A.h x) = A.h (A.g x) := by
  calc
    A.g (A.h x) = A.g (A.f (A.g x)) := congrArg A.g (A.fg x).symm
    _ = _ := A.gf _

theorem h_mem (x : X) : A.h x ∈ A.E := ⟨_,A.gf x⟩
theorem i_mem (y : Y) : A.i y ∈ A.E := by
  obtain ⟨x,hx⟩ := (A.image _).mpr ⟨y,rfl⟩
  rw [←hx]
  exact A.h_mem x

theorem le : A.L ≤ A.E := by
  rintro x ⟨z,rfl⟩
  exact A.h_mem _

def incl : A.L →ₗ[K] A.E := Submodule.inclusion A.le
def proj : A.E →ₗ[K] Y := A.r ∘ₗ A.f ∘ₗ A.E.subtype

theorem i_proj (x : A.E) : A.i (A.proj x) = A.f x.val := by
  obtain ⟨w,hw⟩ := x.property
  obtain ⟨y,hy⟩ := (A.image (A.f x.val)).mp ⟨w,by rw [←hw,A.fg]⟩
  change A.i (A.r (A.f x.val)) = _
  rw [←hy,A.ri]

theorem short : Short A.incl A.proj where
  inj x y h := Subtype.ext (congrArg (fun z : A.E => z.val) h)
  onto := by
    intro y
    obtain ⟨z,hz⟩ := (A.image _).mpr ⟨y,rfl⟩
    refine ⟨⟨A.g z,⟨z,rfl⟩⟩,A.i_inj ?_⟩
    rw [A.i_proj]
    exact (A.fg z).trans hz
  middle := by
    rintro ⟨x,⟨z,rfl⟩⟩
    constructor
    · intro h
      have hz : A.h z = 0 := by
        rw [←A.fg]
        exact (A.i_proj _).symm.trans ((congrArg A.i h).trans (map_zero A.i))
      obtain ⟨v,hv⟩ := (A.image _).mpr ((A.kernel _).mp hz)
      refine ⟨⟨_,v,rfl⟩,Subtype.ext ?_⟩
      change A.h (A.g v) = A.g z
      rw [←A.g_h,hv]
    · rintro ⟨⟨w,⟨v,rfl⟩⟩,hw⟩
      apply A.i_inj
      rw [←hw,A.i_proj,map_zero]
      change A.f (A.h (A.g v)) = 0
      rw [←A.g_h,A.fg]
      exact (A.kernel _).mpr ((A.image _).mp ⟨v,rfl⟩)

def layer : A.E →ₗ[K] A.L :=
  (A.h ∘ₗ A.E.subtype).codRestrict A.L (fun x => by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨v,congrArg A.h hv⟩)

def separate : A.E →ₗ[K] A.L × Y := A.layer.prod (A.r ∘ₗ A.E.subtype)

theorem bijective : Function.Bijective A.separate := by
  constructor
  · intro x y e
    have he : A.h x.val = A.h y.val := congrArg Subtype.val (congrArg Prod.fst e)
    have er : A.r x.val = A.r y.val := congrArg Prod.snd e
    obtain ⟨v,hv⟩ := (A.kernel (x.val - y.val)).mp (by rw [map_sub,he,sub_self])
    have hv0 : v = 0 := by rw [←A.ri v,hv,map_sub,er,sub_self]
    exact Subtype.ext (sub_eq_zero.mp (by rw [←hv,hv0,map_zero]))
  · rintro ⟨⟨x,⟨w,rfl⟩⟩,y⟩
    let z := y - A.r (A.g w)
    refine ⟨⟨A.g w + A.i z, A.E.add_mem ⟨w,rfl⟩ (A.i_mem z)⟩,Prod.ext (Subtype.ext ?_) ?_⟩
    · change A.h (A.g w + A.i z) = A.h (A.g w)
      rw [map_add,A.h_i,add_zero]
    · change A.r (A.g w + A.i z) = y
      rw [map_add,A.ri,add_sub_cancel]

def equiv : A.E ≃ₗ[K] A.L × Y := LinearEquiv.ofBijective A.separate A.bijective

end Factor
end Orbit
