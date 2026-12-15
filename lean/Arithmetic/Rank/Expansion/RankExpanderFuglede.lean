import Arithmetic.Rank.Expansion.RankExpanderBalance

/-!
Every invariant subspace of a balanced tuple is reducing. By taking the
graph of an endomorphism, its commutant is therefore adjoint closed.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace
variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
lemma twice_sum [Fintype ι] (T : ι → End ℂ V) :
    (∑ i, twice (T i)) = twice (∑ i, T i) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change (LinearMap.fst ℂ V V) ((∑ i, twice (T i)) x) = (∑ i, T i) x.fst
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    rfl
  · change (LinearMap.snd ℂ V V) ((∑ i, twice (T i)) x) = (∑ i, T i) x.snd
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    rfl

variable [Fintype ι] {U : ι → End ℂ V} {m : ℝ}

lemma Balanced.double (hb : Balanced U m) : Balanced (doubled U) m := by
  have hm : ∀ A B : End ℂ V, twice A * twice B = twice (A*B) := fun _ _ => rfl
  constructor
  · simp only [doubled,twice_adj,hm,twice_sum,hb.1]
    rfl
  · simp only [doubled,twice_adj,hm,twice_sum,hb.2]
    rfl

theorem Balanced.reducing (hb : Balanced U m) {X : Submodule ℂ V}
    (hu : ∀ i x, x ∈ X → U i x ∈ X) : Stable U X := by
  have he : energy U (proj X) ≤ 0 := by linarith only [hb.joint X X le_rfl hu]
  have he' : energy U (proj X) = 0 :=
    he.antisymm (sum_nonneg fun _ _ => hs2_nonneg _)
  unfold energy at he'
  intro i x hx
  have hc : Commute (U i) (proj X) :=
    sub_eq_zero.mp ((hs2_zero_iff _).mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => hs2_nonneg _)).mp he' i (mem_univ _)))
  have hc' : Commute (proj X) (U i).adjoint := by
    simpa only [LinearMap.star_eq_adjoint,adjoint_proj] using hc.symm.star_star
  have h : proj X ((U i).adjoint x) = (U i).adjoint (proj X x) :=
    DFunLike.congr_fun hc'.eq x
  rw [proj_fix hx] at h
  exact ⟨hu i x hx,Submodule.starProjection_eq_self_iff.mp h⟩

theorem Balanced.fuglede (hb : Balanced U m) {A : End ℂ V} (hc : ∀ i, Commute A (U i)) :
    ∀ i, Commute A.adjoint (U i) := by
  have hx : Stable (doubled U) (asGraph A) := by
    apply hb.double.reducing
    intro i x hx
    change x.snd = A x.fst at hx
    change U i x.snd = A (U i x.fst)
    rw [hx]
    exact DFunLike.congr_fun (hc i).eq.symm _
  intro i
  have he : Commute A (U i).adjoint := by
    apply LinearMap.ext
    intro x
    have hh := (hx i (WithLp.toLp 2 (x,A x)) rfl).2
    rw [doubled,twice_adj] at hh
    exact Eq.symm hh
  rw [← LinearMap.star_eq_adjoint,commute_star_comm,LinearMap.star_eq_adjoint]
  exact he

lemma Gap.balanced_projection {κ : ℝ} (hb : Balanced U m) (hk : 0 < κ)
    (h : Gap U κ) : ProjectionGap U κ := by
  intro X
  obtain ⟨A,hA,he⟩ := h (proj X)
  refine ⟨symmPart A,symmPart_symm A,?_,?_⟩
  · intro i
    change symmPart A * U i = U i * symmPart A
    rw [symmPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
      (hA i).eq,(hb.fuglede hA i).eq]
  · have hi : proj X - symmPart A = symmPart (proj X - A) := by
      rw [symmPart,symmPart,map_sub,adjoint_proj]
      module
    rw [hi]
    exact (mul_le_mul_of_nonneg_left (hs2_symmPart _) (by positivity)).trans he

end RankExpander
