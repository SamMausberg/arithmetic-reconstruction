import Arithmetic.Rank.Circuits.TransferRank

/-! Correcting a nearly invertible map or an approximate projection in rank. -/

namespace RankGap.Transfer

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem rk_ker_mono [FiniteDimensional K V] {f g : V →ₗ[K] W}
    (le : LinearMap.ker f ≤ LinearMap.ker g) : rk g ≤ rk f := by
  have k := Submodule.finrank_mono le
  have a := rk_null f
  have b := rk_null g
  omega

theorem rk_vertex [FiniteDimensional K W] (v : Vertex K V W) :
    rk v.P = finrank K V := by
  have sub : LinearMap.range v.P = LinearMap.range v.Q := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨x,rfl⟩
      exact ⟨v.Q x, congrArg v.Q (v.diag x)⟩
  rw [rk, sub]
  exact rk_inj v.Q_inj

variable [FiniteDimensional K V]

theorem rk_orth_add {f g : End K V} (ff : f*f=f) (gg : g*g=g)
    (fg : f*g=0) (gf : g*f=0) : rk (f+g) = rk f + rk g := by
  have sum : LinearMap.range (f+g) = LinearMap.range f ⊔ LinearMap.range g := by
    apply le_antisymm (LinearMap.range_add_le f g)
    refine sup_le ?_ ?_
    · rintro _ ⟨x,rfl⟩
      refine ⟨f x,?_⟩
      change (f*f) x + (g*f) x = f x
      rw [ff,gf,LinearMap.zero_apply,add_zero]
    · rintro _ ⟨x,rfl⟩
      refine ⟨g x,?_⟩
      change (f*g) x + (g*g) x = g x
      rw [fg,gg,LinearMap.zero_apply,zero_add]
  have dj : Disjoint (LinearMap.range f) (LinearMap.range g) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    calc
      f x = (f*f) x := by rw [ff]
      _ = (f*g) y := congrArg f hy.symm
      _ = 0 := by rw [fg]; rfl
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  rw [dj.eq_bot, finrank_bot, add_zero, ← sum] at dim
  exact dim

theorem rk_complement {f : End K V} (ff : f*f=f) : rk f + rk (1-f) = finrank K V := by
  have fg : f*(1-f) = 0 := by rw [mul_sub,mul_one,ff,sub_self]
  have gf : (1-f)*f = 0 := by rw [sub_mul,one_mul,ff,sub_self]
  have gg : (1-f)*(1-f) = 1-f := by rw [mul_sub,mul_one,gf,sub_zero]
  rw [← rk_orth_add ff gg fg gf,add_sub_cancel,rk_one]

theorem correct_unit (f : End K V) :
    ∃ e : V ≃ₗ[K] V, Near f e.toLinearMap (finrank K (LinearMap.ker f)) := by
  obtain ⟨B,hB⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have eq : finrank K (LinearMap.ker f) = finrank K C := by
    exact Nat.add_left_cancel ((rk_null f).trans (Submodule.finrank_add_eq_of_isCompl hC).symm)
  let e := LinearEquiv.ofFinrankEq _ _ eq
  let π := (LinearMap.ker f).linearProjOfIsCompl B hB
  let j := C.subtype ∘ₗ e.toLinearMap
  let g : End K V := f + j ∘ₗ π
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    change f x + (e (π x)).val = 0 at h
    have fx : f x = 0 := by
      refine Submodule.disjoint_def.mp hC.disjoint _ ⟨x,rfl⟩ ?_
      rw [eq_neg_iff_add_eq_zero.mpr h]
      exact C.neg_mem (e (π x)).property
    rw [fx,zero_add] at h
    have k : π x = 0 := e.injective (show e (π x) = e 0 by rw [map_zero]; exact Subtype.ext h)
    let y : LinearMap.ker f := ⟨x,fx⟩
    have z : y = 0 := (Submodule.linearProjOfIsCompl_apply_left hB y).symm.trans k
    exact congrArg Subtype.val z
  refine ⟨LinearEquiv.ofBijective g ⟨inj,LinearMap.surjective_of_injective inj⟩,?_⟩
  change rk (f-g) ≤ _
  rw [show f-g = -(j ∘ₗ π) by unfold g; abel,rk_neg]
  exact (rk_comp_right _ _).trans (rk_codomain _)

theorem correct_projection (f : End K V) :
    ∃ p : End K V, p*p = p ∧ Near f p (rk (f*f-f)) := by
  let D := LinearMap.ker (f*f-f)
  obtain ⟨B,hB⟩ := Submodule.exists_isCompl D
  let π := D.linearProjOfIsCompl B hB
  let p : End K V := f ∘ₗ D.subtype ∘ₗ π
  have agrees (x : D) : p x = f x := by
    change f ((π x).val) = f x
    rw [show π x = x from Submodule.linearProjOfIsCompl_apply_left hB x]
  have fixed (x : D) : f (f x) = f x := sub_eq_zero.mp x.property
  have stable (x : D) : f x ∈ D := by
    change f (f (f x)) - f (f x) = 0
    rw [fixed, fixed, sub_self]
  refine ⟨p,?_,?_⟩
  · apply LinearMap.ext
    intro x
    change p (f (π x)) = f (π x)
    exact (agrees ⟨_, stable (π x)⟩).trans (fixed (π x))
  · apply rk_ker_mono
    intro x hx
    exact sub_eq_zero.mpr (agrees ⟨x,hx⟩).symm

theorem correct_left_inverse (q l : End K V) {d : ℕ} (h : Near (q*l) 1 d) :
    ∃ e : V ≃ₗ[K] V, Near l e.toLinearMap d :=
  let ⟨e,he⟩ := correct_unit l
  ⟨e, he.mono (by
    have le := h.symm.rank
    rw [rk_one] at le
    have step := rk_mul_right q l
    have nullity := rk_null l
    omega)⟩

end RankGap.Transfer
