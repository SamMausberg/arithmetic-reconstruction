import Arithmetic.Bases.Reserves.RiverPairExchange
/-!
# Matching a child row injectively to pivots of the greedy set
-/
noncomputable section
namespace Rota.Girth.River.Star
open Set Matroid Pivot Pair
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y p q b : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}


def inside (M : Matroid α) (Q S : Set α) := S ∩ M.closure Q

structure Match (M : Matroid α) (Q S : Set α) (f : α → α) : Prop where
  inj : InjOn f (inside M Q S)
  mem : ∀ u ∈ inside M Q S, f u ∈ Q
  circuit : ∀ u ∈ inside M Q S, f u ∈ M.fundCircuit u Q

lemma matching (hi : M.Indep Q) (hs : M.Indep S) (hd : Disjoint S Q) :
    ∃ f : α → α, Match M Q S f := by
  let X := inside M Q S
  let N (u : X) := (M.fundCircuit u Q \ {u.val}).toFinset
  have hall : ∀ I : Finset X, I.card ≤ (I.biUnion N).card := by
    intro I
    let A := Subtype.val '' (I : Set X)
    let B := (I.biUnion N : Set α)
    have hA : M.Indep A := hs.subset (by rintro _ ⟨e,_,rfl⟩; exact e.property.1)
    have hB : B ⊆ Q := by
      intro e he
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp he
      have hf := mem_toFinset.mp hu
      exact (M.fundCircuit_subset_insert _ _ hf.1).resolve_left hf.2
    have he : A ⊆ M.closure B := by
      rintro _ ⟨a,ha,rfl⟩
      have hh := hi.fundCircuit_isCircuit a.property.2 (disjoint_left.mp hd a.property.1)
      have hl := hh.mem_closure_diff_singleton_of_mem (M.mem_fundCircuit _ _)
      apply M.closure_mono _ hl
      intro e he
      exact Finset.mem_biUnion.mpr ⟨a,ha,mem_toFinset.mpr he⟩
    have hr := rk_mono M he
    rw [rk_closure,rk_of_indep hA,rk_of_indep (hi.subset hB),
      ncard_image_of_injective _ Subtype.val_injective,ncard_coe_finset,ncard_coe_finset] at hr
    exact hr
  obtain ⟨g,hg,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let f := fun u : α ↦ if h : u ∈ X then g ⟨u,h⟩ else u
  have he : ∀ u ∈ X, f u ∈ M.fundCircuit u Q \ {u} := by
    intro u hu
    simp only [f,dif_pos hu]
    exact mem_toFinset.mp (hmem ⟨u,hu⟩)
  refine ⟨f,?_,fun u hu ↦ (M.fundCircuit_subset_insert _ _ (he u hu).1).resolve_left (he u hu).2,
    fun u hu ↦ (he u hu).1⟩
  intro a ha b hb h
  change a ∈ X at ha
  change b ∈ X at hb
  simp only [f,dif_pos ha,dif_pos hb] at h
  exact congrArg Subtype.val (hg h)

variable {f : α → α}

omit [Fintype α] in
lemma Match.swap (h : Match M Q S f) (hi : M.Indep Q) (hd : Disjoint S Q)
    (hu : u ∈ inside M Q S) : M.Indep (insert u (Q \ {f u})) := by
  have hn := disjoint_left.mp hd hu.1
  have he := (hi.mem_fundCircuit_iff hu.2 hn).mp (h.circuit u hu)
  have hne : u ≠ f u := fun he ↦ hn (he.symm ▸ h.mem _ hu)
  rwa [show insert u Q \ {f u} = insert u (Q \ {f u}) by ext; simp; grind] at he

lemma span_full (h : M.E = univ) (hi : M.Indep S)
    (hg : (S ∩ U).ncard = rk M U) : U ⊆ M.closure (S ∩ U) := by
  intro e he
  by_contra hn
  have hh := rk_mono M (show insert e (S ∩ U) ⊆ U from insert_subset he inter_subset_right)
  rw [rank_out (show e ∈ M.E by simp [h]) hn,rk_of_indep (hi.subset inter_subset_left),hg] at hh
  omega

lemma Match.hit (h : Match M Q S f) (hm : M.E = univ)
    (hi : M.Indep Q) (hd : Disjoint S Q)
    (hs : (S ∩ U).ncard = rk M U) (hq : (Q ∩ U).ncard = rk M U)
    (hu : u ∈ inside M Q S) (hx : f u ∈ U) : u ∈ U := by
  have ht : S ∩ U ⊆ inside M Q S :=
    fun _ he ↦ ⟨he.1,M.closure_mono inter_subset_left (span_full hm hi hq he.2)⟩
  have he : f '' (S ∩ U) = Q ∩ U := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨a,ha,rfl⟩
      have hf := h.circuit a (ht ha)
      rw [Matroid.fundCircuit_eq_sInter (ht ha).2] at hf
      have hne : f a ≠ a := fun he ↦ disjoint_left.mp hd ha.1 (he ▸ h.mem a (ht ha))
      exact mem_sInter.mp (hf.resolve_left hne) _ ⟨inter_subset_left,span_full hm hi hq ha.2⟩
    rw [ncard_image_of_injOn (h.inj.mono ht),hs,hq]
  obtain ⟨a,ha,heq⟩ := show f u ∈ f '' (S ∩ U) by rw [he]; exact ⟨h.mem u hu,hx⟩
  exact (h.inj (ht ha) hu heq) ▸ ha.2

end Rota.Girth.River.Star
