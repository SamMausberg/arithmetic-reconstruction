import Arithmetic.Bases.Prefix.DeltaTestPair

/-! Partial support matchings in complementary coordinate blocks. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B A D Z P Q : Set α}
  {x y i j a : α} {f g : α → α}

/-- A partial bijection along supports, using global coordinates. -/
def Local (R : Rank α) (B A P : Set α) (f : α → α) : Prop :=
  BijOn f A P ∧ ∀ i ∈ A, R.Hits B (f i) i

lemma Local.join (h : Local R B A P f) (h' : Local R B D Q g)
    (hu : A ∪ D = B) (hd : Disjoint A D) (hv : P ∪ Q = Z) (he : Disjoint P Q) :
    ∃ F, Matched R B Z F ∧ (∀ i ∈ A, F i = f i) ∧ (∀ i ∈ D, F i = g i) := by
  obtain ⟨F,hF,hA,hD⟩ := join_bijOn hd he h.1 h'.1
  rw [hu,hv] at hF
  refine ⟨F,⟨hF,?_⟩,hA,hD⟩
  intro i hi
  rcases hu.symm.subset hi with hi | hi
  · rw [hA _ hi]; exact h.2 i hi
  · rw [hD _ hi]; exact h'.2 i hi

lemma Rank.hits_block (h : A ⊆ B) (hi : i ∈ A) :
    (R.over (B \ A)).Hits A x i ↔ R.Hits B x i := by
  have hu : (B \ A) ∪ (A \ {i}) = B \ {i} := by
    ext a
    simp
    grind
  rw [hits_iff,hits_iff,over_over,hu]

variable [Finite α]

lemma Rank.match_block [Nonempty α] (hB : R.Base B) (ha : A ⊆ B)
    (hz : (R.over (B \ A)).Base P) : ∃ f, Local R B A P f := by
  have hA := hB.complement (union_diff_cancel ha) disjoint_sdiff_right
  obtain ⟨f,hf,hf'⟩ := (R.over (B \ A)).match_support hA hz
  exact ⟨f,hf,fun i hi ↦ (hits_block ha hi).mp (hf' i hi)⟩

lemma Rank.exchange_at (hB : R.Base B) (hZ : R.Base Z) (hx : x ∈ Z) :
    ∃ a ∈ B, R.Hits B x a ∧ (R.over {a}).Base (Z \ {x}) := by
  have hh : ¬ (R.res {x} B).live ⊆ R.cl (Z \ {x}) := by
    intro hs
    exact hZ.self_support hx (((R.res_live_spans hB {x}).trans
      ((R.cl_mono hs).trans (R.cl_closed _).subset)) (mem_singleton _))
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hh
  have hab := R.res_live_subset _ _ ha
  have h₁ := R.grow ha'
  have h₂ := R.over_add {a} (Z \ {x})
  rw [singleton_union] at h₂
  have h₃ := R.over_univ {a}
  have h₄ := hZ.omit hx
  have h₅ := R.subrank hB.2 (singleton_subset_iff.mpr hab)
  rw [ncard_singleton] at h₅
  have h₆ := ncard_diff_singleton_add_one hx
  rw [R.base_ncard hZ] at h₆
  exact ⟨a,hab,(hits_res hB hab).mpr ha,⟨by omega,by omega⟩⟩

lemma Rank.exchange_block (hB : R.Base B) (ha : A ⊆ B) (hz : (R.over (B \ A)).Base P)
    (hx : x ∈ P) :
    ∃ a ∈ A, R.Hits B x a ∧ (R.over (B \ (A \ {a}))).Base (P \ {x}) := by
  have hA := hB.complement (union_diff_cancel ha) disjoint_sdiff_right
  obtain ⟨a,ha',h₁,h₂⟩ := exchange_at hA hz hx
  have hu : B \ (A \ {a}) = B \ A ∪ {a} := by
    ext b
    have hab := ha ha'
    simp
    grind
  rw [over_over,← hu] at h₂
  exact ⟨a,ha',(hits_block ha ha').mp h₁,h₂⟩

lemma Local.choose_pair (hB : R.Base B) (ha : A ⊆ B)
    (hz : (R.over (B \ A)).Base P) (hf : Local R B A P f) (hn : A.ncard = 2)
    (ha' : a ∈ B) :
    ∃ i j, A = {i,j} ∧ i ≠ j ∧ R.Good B f i j a := by
  obtain ⟨i,j,hij,rfl⟩ := ncard_eq_two.mp hn
  have hi := ha (mem_insert _ _)
  have hj := ha (mem_insert_of_mem _ (mem_singleton _))
  have he : f '' {i,j} = P := hf.1.image_eq
  rw [image_pair] at he
  have hr := hz.1.trans ((R.over _).base_ncard (hB.complement
    (union_diff_cancel ha) disjoint_sdiff_right)).symm
  rw [← he,ncard_pair hij] at hr
  rcases Rank.clear_reverse hB hi hj ha' hr with h | h
  · exact ⟨i,j,rfl,hij,h⟩
  · exact ⟨j,i,pair_comm _ _,hij.symm,h⟩

end Rota.Delta
