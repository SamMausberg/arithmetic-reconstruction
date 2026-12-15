import Arithmetic.Arrangements.Curves.ElmScale

/-! Adjoining a rank-one ideal multiplies the determinant content by
that ideal. This applies also to the free rank-one module. -/
noncomputable section
namespace Elm.Volume
open Module Matrix LinearMap
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} {I J : Ideal R} (u : N →ₗ[R] R)

def augment (b : Fin n → M →ₗ[R] R) : Fin (n+1) → (N × M) →ₗ[R] R :=
  Fin.cons (u.comp (LinearMap.fst _ _ _)) (fun i => (b i).comp (LinearMap.snd _ _ _))

theorem formula (b : Fin n → M →ₗ[R] R) (z : Fin (n+1) → N × M) (j : Fin (n+1)) :
    (grid (augment u b) z).submatrix Fin.succ j.succAbove =
    grid b (fun k => (z (j.succAbove k)).2) := by
  ext k l
  simp only [grid,Matrix.submatrix_apply,Matrix.of_apply,augment,Fin.cons_succ,
    LinearMap.comp_apply,LinearMap.snd_apply]

theorem augmented (b : Fin n → M →ₗ[R] R) :
    content (augment u b) = range u * content b := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change (grid (augment u b) z).det ∈ range u * content b
    rw [det_succ_row_zero]
    apply Submodule.sum_mem
    intro j _
    rw [formula,mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
      (show grid (augment u b) z 0 j ∈ range u from ⟨(z j).1,rfl⟩) (member b _))
  · open scoped Pointwise in
      rw [show content b = Ideal.span (Set.range (fun x => (grid b x).det)) from rfl,
        ← Ideal.span_eq (range u),Ideal.span_mul_span']
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨v,rfl⟩,_,⟨x,rfl⟩,rfl⟩
    let z : Fin (n+1) → N × M := Fin.cons (v,0) (fun i => (0,x i))
    have hz : (grid (augment u b) z).det = u v * (grid b x).det := by
      rw [det_succ_row_zero,Fin.sum_univ_succ]
      simp only [formula,Fin.val_zero,pow_zero,one_mul,Fin.zero_succAbove]
      have hzero (i : Fin n) : grid (augment u b) z 0 i.succ = 0 := by
        simp only [grid,Matrix.of_apply,augment,z,Fin.cons_zero,Fin.cons_succ,
          LinearMap.comp_apply,LinearMap.fst_apply,map_zero]
      simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
      simp only [grid,augment,z,Fin.cons_zero,Fin.cons_succ,Matrix.of_apply,
        LinearMap.comp_apply,LinearMap.fst_apply]
    change u v * (grid b x).det ∈ content (augment u b)
    rw [←hz]
    exact member (augment u b) z

variable [IsDomain R]
theorem full_augment {b : Fin n → M →ₗ[R] R} (hb : Full b) (hi : Function.Injective u)
    (v : N) (hv : u v ≠ 0) : Full (augment u b) := by
  obtain ⟨d,hd,hb⟩ := hb
  refine ⟨d * u v,mul_ne_zero hd hv,fun f => ?_⟩
  obtain ⟨a,ha⟩ := hb (f.comp (inr R N M))
  refine ⟨Fin.cons (d * f (v,0)) (fun i => u v * a i),?_⟩
  rintro ⟨w,z⟩
  have he : u v • w = u w • v := hi (by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm])
  have hf : u v * f (w,0) = u w * f (v,0) := by
    have h : u v • (w,(0:M)) = u w • (v,(0:M)) :=
      Prod.ext he ((smul_zero _).trans (smul_zero _).symm)
    exact (map_smul f _ _).symm.trans ((congrArg f h).trans (map_smul f _ _))
  have hz : f (w,z) = f (w,0) + f (0,z) := by rw [←map_add]; simp
  have ha' : d * f (0,z) = ∑ i, a i * b i z := ha z
  rw [Fin.sum_univ_succ]
  simp only [augment,Fin.cons_zero,Fin.cons_succ,LinearMap.comp_apply,LinearMap.fst_apply,
    LinearMap.snd_apply, mul_assoc (u v), ← Finset.mul_sum,← ha',hz]
  linear_combination d * hf

theorem Carries.prepend (h : Carries M n I) (hi : Function.Injective u)
    (v : N) (hv : u v ≠ 0) : Carries (N × M) (n+1) (range u * I) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨augment u b,full_augment u hb hi v hv,augmented u b⟩

theorem Carries.free (h : Carries M n I) : Carries (R × M) (n+1) I := by
  have ht := h.prepend (LinearMap.id (R:=R) (M:=R)) Function.injective_id 1 one_ne_zero
  rwa [LinearMap.range_id,Ideal.top_mul] at ht

theorem Carries.ideal (h : Carries M n I) {L : Ideal R} (hL : L ≠ ⊥) :
    Carries (L × M) (n+1) (L * I) := by
  obtain ⟨v,hv,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have ht := h.prepend L.subtype L.injective_subtype ⟨v,hv⟩ h₀
  rwa [Submodule.range_subtype] at ht

end Elm.Volume
