import Arithmetic.Arrangements.Curves.ElmDimension
import Arithmetic.Arrangements.Orbits.OrbitRelation

/-! Two linear equations in the affine coordinate ring suffice to
specify a short exact sequence of the truncated spaces. -/
noncomputable section
namespace Elm
open Module Orbit
variable {K : Type} [Field K] [Cubic K]

structure Rules (K : Type) [Field K] [Cubic K] where
  a : R K
  b : R K
  d : R K
  e : R K
  f : R K
  g : R K
  ha : a ≠ 0
  hd : d ≠ 0
  hf : f ≠ 0
  hg : g ≠ 0
  orth : e*a*d + f*b = 0

structure Valid (D : Rules K) (L M N H : Submodule K (R K)) : Prop where
  first : ∀ x ∈ L, D.a*x ∈ M
  second : ∀ x ∈ L, ∃ y ∈ N, D.d*y = D.b*x
  project : ∀ u ∈ M, ∀ v ∈ N, ∃ z ∈ H, D.g*z = D.e*u+D.f*v
  lift : ∀ u ∈ M, ∀ v ∈ N, D.e*u+D.f*v = 0 → ∃ x ∈ L, D.a*x = u

namespace Valid
variable {D : Rules K} {L M N H : Submodule K (R K)} (w : Valid D L M N H)

def aux (x : L) : N :=
  ⟨(w.second x x.property).choose,(w.second x x.property).choose_spec.1⟩

theorem d_aux (x : L) : D.d * (w.aux x).val = D.b * x.val :=
  (w.second x x.property).choose_spec.2

def put : L →ₗ[K] M × N where
  toFun x := (⟨D.a*x.val,w.first _ x.property⟩,w.aux x)
  map_add' x y := by
    apply Prod.ext
    · exact Subtype.ext (mul_add ..)
    · apply Subtype.ext
      exact mul_left_cancel₀ D.hd (by
        simp only [Prod.snd_add,Submodule.coe_add,mul_add,d_aux])
  map_smul' r x := by
    apply Prod.ext
    · exact Subtype.ext (mul_smul_comm ..)
    · apply Subtype.ext
      exact mul_left_cancel₀ D.hd (by
        simp only [Prod.smul_snd,Submodule.coe_smul,mul_smul_comm,d_aux,RingHom.id_apply])

def image (p : M × N) : H :=
  ⟨(w.project _ p.1.property _ p.2.property).choose,
   (w.project _ p.1.property _ p.2.property).choose_spec.1⟩

theorem g_image (p : M × N) : D.g * (w.image p).val = D.e*p.1.val + D.f*p.2.val :=
  (w.project _ p.1.property _ p.2.property).choose_spec.2

def get : M × N →ₗ[K] H where
  toFun := w.image
  map_add' x y := by
    apply Subtype.ext
    apply mul_left_cancel₀ D.hg
    rw [g_image,Submodule.coe_add,mul_add,g_image,g_image]
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]
    abel
  map_smul' r x := by
    apply Subtype.ext
    apply mul_left_cancel₀ D.hg
    rw [g_image,Submodule.coe_smul,mul_smul_comm,g_image]
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,mul_smul_comm,RingHom.id_apply,smul_add]

theorem exact (p : M × N) : w.get p = 0 ↔ ∃ x, w.put x = p := by
  have hz : w.get p = 0 ↔ D.e*p.1.val + D.f*p.2.val = 0 := by
    rw [← w.g_image, mul_eq_zero,or_iff_right D.hg]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  rw [hz]
  have h0 (x : L) : D.e*(w.put x).1.val + D.f*(w.put x).2.val = 0 := by
    change D.e*(D.a*x.val)+D.f*(w.aux x).val = 0
    apply mul_left_cancel₀ D.hd
    calc
      _ = D.e*D.a*D.d*x.val + D.f*(D.d*(w.aux x).val) := by ring
      _ = (D.e*D.a*D.d + D.f*D.b)*x.val := by rw [d_aux]; ring
      _ = _ := by rw [D.orth,zero_mul,mul_zero]
  constructor
  · intro h
    obtain ⟨x,hx,hax⟩ := w.lift _ p.1.property _ p.2.property h
    have he := h0 ⟨x,hx⟩
    have e : (w.put ⟨x,hx⟩).1.val = p.1.val := hax
    rw [e] at he
    exact ⟨⟨x,hx⟩,Prod.ext (Subtype.ext e)
      (Subtype.ext (mul_left_cancel₀ D.hf (add_left_cancel (he.trans h.symm))))⟩
  · rintro ⟨x,rfl⟩
    exact h0 _

theorem short [Module.Finite K L] [Module.Finite K M] [Module.Finite K N] [Module.Finite K H]
    (h : finrank K M + finrank K N = finrank K L + finrank K H) :
    Short w.put w.get := by
  have hi : Function.Injective w.put := fun x y he =>
    Subtype.ext (mul_left_cancel₀ D.ha (congrArg (fun p => p.1.val) he))
  refine ⟨hi,?_,w.exact⟩
  have e : LinearMap.ker w.get = LinearMap.range w.put := by
    ext p
    exact w.exact p
  have ht := w.get.finrank_range_add_finrank_ker
  rw [e,LinearMap.finrank_range_of_inj hi,finrank_prod] at ht
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

end Valid
end Elm
