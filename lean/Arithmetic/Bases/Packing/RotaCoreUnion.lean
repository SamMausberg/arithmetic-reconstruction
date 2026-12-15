import Arithmetic.Bases.Packing.RotaCoreDef
import Arithmetic.Bases.Binary.RotaBinaryMatroid
import Arithmetic.Bases.Binary.RotaBinaryPartition

/-! A capacitated prefix extends to a partition into full bases. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c b : α → ι} {n : ℕ} {X : Set α} {E I : Set ι}

omit [Fintype ι] in
lemma split_rows (I : Set ι) (hx : X ⊆ (cohort c E)ᶜ) :
    X.ncard = (X ∩ cohort c (E ∪ I)ᶜ).ncard + (X ∩ cohort c I).ncard := by
  have he : (X ∩ cohort c (E ∪ I)ᶜ) ∪ (X ∩ cohort c I) = X := by
    ext x
    have hx' : x ∈ X → c x ∉ E := fun hh ↦ hx hh
    simp [cohort]
    tauto
  have hd : Disjoint (X ∩ cohort c (E ∪ I)ᶜ) (X ∩ cohort c I) :=
    Set.disjoint_left.mpr fun _ h h' ↦ h.2 (Or.inr h'.2)
  rw [← Set.ncard_union_eq hd, he]

lemma all_base (h : Input M c n) (hb : ∀ i, M.Indep (fiber b i)) :
    ∀ i, M.IsBase (fiber b i) := by
  have hsize (i : ι) : (fiber b i).ncard ≤ n := by
    rw [← rk_of_indep (hb i)]
    exact h.bound _
  intro i
  have hi : n ≤ (fiber b i).ncard := by
    by_contra! hh
    have hu := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hsize j) ⟨i,Finset.mem_univ _,hh⟩
    have he (j : ι) : part Set.univ b j = fiber b j := by ext; simp [part,fiber]
    simp_rw [← he] at hu
    rw [← count_all,h.total,Finset.sum_const,Finset.card_univ,h.card,smul_eq_mul] at hu
    exact hu.false
  apply (hb i).isBase_of_eRk_ge (toFinite _)
  rw [h.rank,← rk_coe,rk_of_indep (hb i)]
  exact_mod_cast hi

lemma Prefix.extend [Nonempty ι] (p : Prefix M c b E I n) (h : Input M c n) :
    ∃ a : α → ι, (∀ j, M.IsBase (fiber a j)) ∧ ∀ x ∈ cohort c E, a x = b x := by
  let F := cohort c E
  let P (j : ι) := part F b j
  let R (j : ι) := (Binary.ofMatroid M).contract (P j).toFinset
  have hr (j : ι) (X : Finset α) :
      R j X + E.ncard = rk M (P j ∪ (X : Set α)) := by
    have he : Binary.ofMatroid M (P j).toFinset = E.ncard := by
      change rk M (↑(P j).toFinset) = _
      rw [Set.coe_toFinset,rk_of_indep (p.indep j),p.size]
    rw [← he]
    unfold R
    rw [Binary.Rank.contract_add]
    change rk M (↑((P j).toFinset ∪ X)) = _
    rw [Finset.coe_union,Set.coe_toFinset]
  have hcap : Binary.Rank.Capacity R Fᶜ.toFinset := by
    intro X hx
    have hsub : (X : Set α) ⊆ Fᶜ := fun _ h ↦ Set.mem_toFinset.mp (hx h)
    have hs := split_rows I hsub
    rw [Set.ncard_coe_finset] at hs
    have hv := h.mass X (E ∪ I)ᶜ
    have hc := p.capacity X
    have hh : (∑ j, R j X) + n * E.ncard = ∑ j, rk M (P j ∪ (X : Set α)) := by
      simp_rw [← hr]
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,h.card,smul_eq_mul]
    change _ ≤ ∑ j, rk M (P j ∪ (X : Set α)) at hc
    omega
  obtain ⟨a,ha⟩ := Binary.Rank.partition hcap
  let w (x : α) := if x ∈ F then b x else a x
  refine ⟨w,all_base h ?_,fun x hx ↦ if_pos hx⟩
  intro j
  let X := Binary.Rank.cell Fᶜ.toFinset a j
  have he : fiber w j = P j ∪ (X : Set α) := by
    ext x
    simp [fiber,w,P,part,X,Binary.Rank.cell]
    split <;> tauto
  have hu := ha j X Finset.Subset.rfl
  have hv := hr j X
  have hw := Set.ncard_union_le (P j) (X : Set α)
  rw [Set.ncard_coe_finset,show (P j).ncard = E.ncard from p.size j] at hw
  rw [he]
  exact indep_rk (by omega)

end Rota.Concentrated
