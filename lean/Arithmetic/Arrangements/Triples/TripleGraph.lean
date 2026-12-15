import Arithmetic.Arrangements.Triples.TripleDefect

/-!
A graph construction for the reverse bound. Lift only the first label
by the map to its defect space. The other two labels sit at height zero.
The relations on the lower subspaces vanish in the defect space, giving a compatible section.
-/
noncomputable section
namespace TripleDefect
open Module Submodule
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Extend a map on A with value zero on B when it vanishes on A ∩ B. -/
theorem glue (A B : Submodule K V) (f : V →ₗ[K] W)
    (hf : ∀ x ∈ A ⊓ B, f x = 0) :
    ∃ g : V →ₗ[K] W, (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ B, g x = 0 := by
  let u := B.mkQ.domRestrict A
  obtain ⟨i,hi⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨w,hw⟩ := ((f.domRestrict A).comp i).exists_extend
  refine ⟨w.comp B.mkQ,?_,?_⟩
  · intro x hx
    let z := u.rangeRestrict ⟨x,hx⟩
    have hz : B.mkQ ↑(i z) = B.mkQ x := by
      exact congrArg Subtype.val (DFunLike.congr_fun hi z)
    have hb : (i z : V) - x ∈ B := by
      apply (Quotient.mk_eq_zero B).mp
      change B.mkQ _ = _
      rw [map_sub,hz,sub_self]
    have he := hf _ ⟨A.sub_mem (i z).property hx,hb⟩
    rw [map_sub,sub_eq_zero] at he
    exact (DFunLike.congr_fun hw z).trans he
  · intro x hx
    rw [LinearMap.comp_apply,mkQ_apply,(Quotient.mk_eq_zero B).mpr hx,map_zero]

abbrev Height (Y : Triple K V) := (num Y) ⧸ (den Y).submoduleOf (num Y)

theorem height_dim [FiniteDimensional K V] (Y : Triple K V) :
    finrank K (Height Y) = defect Y := by
  have h := ((den Y).submoduleOf (num Y)).finrank_quotient_add_finrank
  rw [(submoduleOfEquivOfLe (den_le Y)).finrank_eq] at h
  unfold Height defect
  omega

theorem height_map (Y : Triple K V) :
    ∃ f : V →ₗ[K] Height Y, ∀ x ∈ num Y, f x = 0 ↔ x ∈ den Y := by
  let S := (den Y).submoduleOf (num Y)
  obtain ⟨f,hf⟩ := S.mkQ.exists_extend
  refine ⟨f,fun x hx => ?_⟩
  have he : f x = S.mkQ ⟨x,hx⟩ := DFunLike.congr_fun hf ⟨x,hx⟩
  rw [he,mkQ_apply,Quotient.mk_eq_zero]
  rfl

def strand (f : V →ₗ[K] W) : V →ₗ[K] V × W := LinearMap.id.prod f

def lift (Y : Triple K V) (f : V →ₗ[K] W) : Triple K (V × W) :=
  ⟨Y.A.map (strand f),Y.B.map (strand 0),Y.C.map (strand 0)⟩

theorem strand_mem (A : Submodule K V) (f : V →ₗ[K] W) (x : V × W) :
    x ∈ A.map (strand f) ↔ x.1 ∈ A ∧ x.2 = f x.1 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ha,rfl⟩
  · rintro ⟨h,e⟩
    exact ⟨x.1,h,Prod.ext rfl e.symm⟩

theorem lift_kills (Y : Triple K V) (f : V →ₗ[K] W)
    (hf : ∀ x ∈ num Y, f x = 0 ↔ x ∈ den Y) :
    Kills (lift Y f) (lift Y f) := by
  intro x hx
  obtain ⟨ha,hf'⟩ := (strand_mem Y.A f x).mp hx.1
  have bc : x ∈ (Y.B ⊔ Y.C : Submodule K V).map (strand (0 : V →ₗ[K] W)) := by
    rw [Submodule.map_sup]
    exact hx.2
  obtain ⟨hbc,hz⟩ := (strand_mem _ _ _).mp bc
  change x.2 = 0 at hz
  have hd := (hf x.1 ⟨ha,hbc⟩).mp (hf'.symm.trans hz)
  obtain ⟨a,hA,b,hB,hab⟩ := mem_sup.mp hd
  have ha0 : f a = 0 := (hf _ (den_le Y (mem_sup_left hA))).mpr (mem_sup_left hA)
  have hb0 : f b = 0 := (hf _ (den_le Y (mem_sup_right hB))).mpr (mem_sup_right hB)
  refine mem_sup.mpr ⟨(a,0),⟨(strand_mem Y.A f _).mpr ⟨hA.1,ha0.symm⟩,
    (strand_mem Y.B 0 _).mpr ⟨hA.2,rfl⟩⟩,(b,0),
    ⟨(strand_mem Y.A f _).mpr ⟨hB.1,hb0.symm⟩,
    (strand_mem Y.C 0 _).mpr ⟨hB.2,rfl⟩⟩,Prod.ext hab ?_⟩
  exact (zero_add _).trans hz.symm

theorem lift_section {L U Y : Triple K V} (h : Between L U Y) (hy : Kills L Y) :
    ∃ (P : V →ₗ[K] V × Height Y) (Q : V × Height Y →ₗ[K] V)
      (Z : Triple K (V × Height Y)), Function.LeftInverse Q P ∧
      Below (image P L) Z ∧ Below (image Q Z) U ∧ Kills Z Z := by
  obtain ⟨f,hf⟩ := height_map Y
  obtain ⟨g,ga,gb⟩ := glue L.A (L.B ⊔ L.C) f
    (fun x hx => (hf _ (num_mono h.lo hx)).mpr (hy hx))
  refine ⟨strand g,LinearMap.fst K _ _,lift Y f,fun _ => rfl,⟨?_,?_,?_⟩,
    ⟨?_,?_,?_⟩,lift_kills Y f hf⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (strand_mem Y.A f _).mpr ⟨h.lo.a hx,ga x hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (strand_mem Y.B 0 _).mpr ⟨h.lo.b hx,gb x (mem_sup_left hx)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (strand_mem Y.C 0 _).mpr ⟨h.lo.c hx,gb x (mem_sup_right hx)⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h.hi.a hx
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h.hi.b hx
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h.hi.c hx

end TripleDefect
