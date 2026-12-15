import Arithmetic.Arrangements.Curves.ElmObserve

/-! On the universal probe, the first coordinate recovers the ideal of
the opposite point, including information invisible in each fibre. -/
noncomputable section
namespace Elm
open Orbit Module
variable {K : Type} [Field K] [Cubic K] (p : Dot K) {n : ℕ} (hd : 3 ≤ n) (hy : p.y ≠ 0)

abbrev Sections (A : Rep K) := Hom A (family K (R K) (R K))

include hy in
theorem opposite_mem (m : Sections (N p n)) : (observe p hd m).1 ∈ J p.flip := by
  have e : vert p.y * (observe p hd m).1 = horiz p.x * (observe p hd m).2 := relation₁ p hd m
  have h := congrArg (ev p.flip) e
  simp only [map_mul,horiz,vert,map_sub,ev_x,ev_y,ev_c,flip_x,flip_y,sub_self,zero_mul] at h
  exact (vanishes _ _).mp ((mul_eq_zero.mp h).resolve_left (by
    rw [← neg_add',← two_mul]; exact neg_ne_zero.mpr (mul_ne_zero (not_two K) hy)))

def toIdeal (hy : p.y ≠ 0) : Sections (N p n) →ₗ[R K] J p.flip :=
  ((LinearMap.fst (R K) (R K) (R K)).comp (observe p hd)).codRestrict (J p.flip)
    (opposite_mem p hd hy)

theorem toIdeal_injective (hy : p.y ≠ 0) : Function.Injective (toIdeal p hd hy) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m h
  have h₁ : (observe p hd m).1 = 0 := congrArg Subtype.val h
  have e : vert p.y * (observe p hd m).1 = horiz p.x * (observe p hd m).2 := relation₁ p hd m
  rw [h₁,mul_zero,eq_comm,mul_eq_zero] at e
  have h₀ : observe p hd m = 0 := Prod.ext h₁ (e.resolve_left (hne _))
  exact observe_injective (L:=R K) (V:=R K) p hd (h₀.trans (map_zero _).symm)

include hy in
theorem divide (v : J p.flip) (d : ℕ) :
    ∃ q : pointed p d →ₗ[K] R K, ∀ z, horiz p.x * q z = z.val * v.val := by
  have h (z : pointed p d) : horiz p.x ∣ z.val * v.val :=
    div_of_two p hy (by rw [map_mul,((pointed_iff _ _ _).mp z.property).2,zero_mul])
      (by rw [map_mul,(vanishes _ _).mpr v.property,mul_zero])
  choose q hq using h
  refine ⟨⟨⟨q,?_⟩,?_⟩,fun z => (hq z).symm⟩
  · intro a b
    apply mul_left_cancel₀ (hne p.x)
    rw [mul_add,← hq,← hq,← hq,Submodule.coe_add,add_mul]
  · intro r z
    change q (r • z) = r • q z
    apply mul_left_cancel₀ (hne p.x)
    rw [mul_smul_comm,← hq,← hq,Submodule.coe_smul,smul_mul_assoc]

theorem toIdeal_surjective (hy : p.y ≠ 0) : Function.Surjective (toIdeal p hd hy) := by
  intro v
  obtain ⟨q,hq⟩ := divide p hy v n
  obtain ⟨r,hr⟩ := divide p hy v (n+3)
  have he (i : Fin 3) (z : (twist p n).L) : r (shift (twist p n) i z) = var K i * q z := by
    apply mul_left_cancel₀ (hne p.x)
    rw [hr,mul_left_comm, hq, ← mul_assoc]
    rfl
  refine ⟨⟨(q,r),he⟩,Subtype.ext ?_⟩
  change q (a p hd) = v.val
  exact mul_left_cancel₀ (hne p.x) (hq _)

def recovered (hy : p.y ≠ 0) : Sections (N p n) ≃ₗ[R K] J p.flip :=
  LinearEquiv.ofBijective (toIdeal p hd hy) ⟨toIdeal_injective p hd hy,toIdeal_surjective p hd hy⟩

end Elm
