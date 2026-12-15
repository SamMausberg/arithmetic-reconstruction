import Arithmetic.Arrangements.Triples.TripleAxes
import Arithmetic.Arrangements.Triples.TripleGraph

/-!
The excess of the least finite coordinate cost over the ambient
dimension equals the smallest defect of an intermediate triple.
Both minima are attained. Finiteness itself is equivalent to vanishing
of the map on defects, with neither spanning nor intersection assumptions.
-/
noncomputable section
namespace TripleDefect
open Module Submodule
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {L U Y : Triple K V}

theorem in_coordinates [FiniteDimensional K W] {Z : Triple K W}
    {P : V →ₗ[K] W} {Q : W →ₗ[K] V} (h : Function.LeftInverse Q P)
    (hp : Below (image P L) Z) (hq : Below (image Q Z) U) (hz : Kills Z Z) :
    Realizes L U (finrank K W) := by
  obtain ⟨e,⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩⟩ := simultaneous Z hz
  refine ⟨e.toLinearMap.comp P,Q.comp e.symm.toLinearMap,s,t,u,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro x
    change Q (e.symm (e (P x))) = x
    rw [e.symm_apply_apply,h x]
  · rintro _ ⟨x,hx,rfl⟩
    exact (hs _).mp (hp.a ⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    exact (ht _).mp (hp.b ⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    exact (hu _).mp (hp.c ⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    exact hq.a ⟨e.symm x,(hs _).mpr (by rw [e.apply_symm_apply]; exact hx),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hq.b ⟨e.symm x,(ht _).mpr (by rw [e.apply_symm_apply]; exact hx),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hq.c ⟨e.symm x,(hu _).mpr (by rw [e.apply_symm_apply]; exact hx),rfl⟩

variable [FiniteDimensional K V]

theorem upper (h : Between L U Y) (hy : Kills L Y) :
    Realizes L U (finrank K V + defect Y) := by
  obtain ⟨_,_,_,hqp,hp,hq,hz⟩ := lift_section h hy
  have r := in_coordinates hqp hp hq hz
  rw [finrank_prod,height_dim] at r
  exact r

/-- A coordinate factorization exists iff the first defect numerator for
the lower triple lies in the first defect denominator for the upper one. -/
theorem finite_iff (h : Below L U) :
    (∃ c, Realizes L U c) ↔ Kills L U := by
  constructor
  · rintro ⟨c,r⟩
    exact kills_of_realizes r
  · intro hu
    exact ⟨_,upper ⟨h,⟨le_rfl,le_rfl,le_rfl⟩⟩ hu⟩

def costs (L U : Triple K V) : Set ℕ := {c | Realizes L U c}
def defects (L U : Triple K V) : Set ℕ := {d | ∃ Y, Between L U Y ∧ defect Y = d}

/-- The least cost and least defect are realized simultaneously. -/
theorem attained (h : Below L U) (hf : ∃ c, Realizes L U c) :
    ∃ Y, Between L U Y ∧ Kills L Y ∧ IsLeast (defects L U) (defect Y) ∧
      IsLeast (costs L U) (finrank K V + defect Y) := by
  obtain ⟨Y,hy,hh,best⟩ := minimizing h ((finite_iff h).mp hf)
  refine ⟨Y,hy,hh,⟨⟨Y,hy,rfl⟩,?_⟩,⟨upper hy hh,?_⟩⟩
  · rintro _ ⟨Z,hz,rfl⟩
    exact best _ hz
  · intro c hc
    obtain ⟨Z,hz,hb⟩ := lower hc
    exact (Nat.add_le_add_left (best _ hz) _).trans hb

/-- The exact excess formula for a finite interval problem with three labels. -/
theorem triple_identity (h : Below L U) (hf : ∃ c, Realizes L U c) :
    sInf (costs L U) - finrank K V = sInf (defects L U) := by
  obtain ⟨_,_,_,hd,hc⟩ := attained h hf
  rw [hd.csInf_eq,hc.csInf_eq,Nat.add_sub_cancel_left]

end TripleDefect
