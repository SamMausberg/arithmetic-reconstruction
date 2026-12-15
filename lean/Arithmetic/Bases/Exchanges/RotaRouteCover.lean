import Arithmetic.Bases.Exchanges.RotaRouteZones

/-!
# Restoring the ranks of the three auxiliary columns
-/
noncomputable section
namespace Rota.Girth.Four
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l m m' r s t : ι} {S A B C D T E : Set ι} {H : Set α} {o : Option ι}
    {L : ι → Option ι → Set (ι × ι)} {R : Routes ι} {Good : (ι → ι → α) → Prop}

variable [Fintype ι]

lemma Step.pay (h : Step M c P Good X Y Z S T j i l m m' s)
    (hB : Execute M c P Good X S l (some i) i s B)
    (hC : Execute M c P Good X S m (some i) i i C)
    (hD : Execute M c P Good X S m' (some s) s s D)
    (hz : Zones j l m m' S A B C D) (hf : Agree Y X (rights l m m' B C D)) :
    Repay M c P Good X Z S (rights l m m' B C D)
      (rk M (col Y l) - rk M (col Z l) + (rk M (col Y m) - rk M (col Z m)) +
        (rk M (col Y m') - rk M (col Z m'))) := by
  have he := hz.after_step h.safe hf
  have h₁ : insert l B ⊆ S := fun _ hr => hz.others_sub (Or.inl (Or.inl hr))
  have h₂ : insert m C ⊆ S := fun _ hr => hz.others_sub (Or.inl (Or.inr hr))
  have h₃ : insert m' D ⊆ S := fun _ hr => hz.others_sub (Or.inr hr)
  have hb := hB.repay (h₁ (Or.inl rfl)) ((Set.subset_insert _ _).trans h₁)
    (fun _ hr => he _ (Or.inl (Or.inl hr))) h.first
  have hc := hC.repay (h₂ (Or.inl rfl)) ((Set.subset_insert _ _).trans h₂)
    (fun _ hr => he _ (Or.inl (Or.inr hr))) h.second
  have hd := hD.repay (h₃ (Or.inl rfl)) ((Set.subset_insert _ _).trans h₃)
    (fun _ hr => he _ (Or.inr hr)) h.third
  exact (hb.merge hc h₂ hz.mid).merge hd h₃ hz.last

lemma Step.cover (h : Step M c P Good X Y Z S T j i l m m' s)
    (hB : Execute M c P Good X S l (some i) i s B)
    (hC : Execute M c P Good X S m (some i) i i C)
    (hD : Execute M c P Good X S m' (some s) s s D)
    (hz : Zones j l m m' S A B C D) (hf : Agree Y X (rights l m m' B C D))
    (hj : j ∈ S) (hx : fixes X P Y) :
    ∃ U, Safe c P S (insert j (whole l m m' A B C D)) Y U ∧ Good U ∧ Win4 M Y U j T := by
  obtain ⟨U,hU,hg,hs⟩ := h.pay hB hC hD hz hf Z h.safe.layout h.good
    (fixes_chain hx h.safe.fixed) (fun _ _ _ => rfl)
  have he := hU.keep j hj (Set.disjoint_left.mp hz.left (Or.inl rfl))
  have hu : ({j,l,m,m'} : Set ι) ⊆ insert j (whole l m m' A B C D) := by
    simp [whole,Set.insert_subset_iff]
  refine ⟨U,h.safe.then_do hU hu ((Zones.others).trans (Set.subset_insert _ _)),hg,
    h.gain.win he ?_,fun _ k hk => (he k).trans (h.preserve _ hk)⟩
  have := h.score_eq
  omega

end Rota.Girth.Four
