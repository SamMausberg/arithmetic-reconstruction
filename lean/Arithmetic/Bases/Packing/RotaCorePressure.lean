import Arithmetic.Bases.Packing.RotaCoreUnion

/-!
# A rank count for marked search with frozen columns

The rank deficit in an output column can be charged to any input row
whose marked part already lies in that column's marked span. Complete
the marked part of the row to a basis of all marks and count incidences.
-/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c b : α → ι} {n : ℕ} {R F : Set α} {E I : Set ι} {f : α}

def targets (E I : Set ι) := (E ∪ I)ᶜ

def wall (F R : Set α) (b : α → ι) (f : α) (j : ι) :=
  part F b j ∪ part (R \ {f}) b j

def loss (M : Matroid α) (F R : Set α) (b : α → ι) (f : α) (j : ι) :=
  rk M (part F b j ∪ R) - rk M (wall F R b f j)

omit [Fintype α] [Fintype ι] in
lemma wall_sub (F R : Set α) (b : α → ι) (f : α) (j : ι) :
    wall F R b f j ⊆ fiber b j :=
  fun _ h ↦ h.elim (fun hx ↦ hx.2) (fun hx ↦ hx.2)

omit [Fintype α] [Fintype ι] in
lemma wall_sub_short (hf : f ∉ F) (R : Set α) (b : α → ι) (j : ι) :
    wall F R b f j ⊆ shortCol b f j := by
  rintro x (hx|hx)
  · exact ⟨fun h ↦ hf (h ▸ hx.1),hx.2⟩
  · exact ⟨hx.1.2,hx.2⟩

/-- The total rank deficit exceeds the marks missing in the
ordinary rows outside the distinguished set. -/
lemma pressure_lower (h : Input M c n) (p : Prefix M c b E I n)
    (hb : ∀ j, M.IsBase (fiber b j)) (hf : f ∈ R) (hr : R ⊆ (cohort c E)ᶜ) :
    (∑ i ∈ (targets E I).toFinset, (rk M R - (part R c i).ncard)) <
      ∑ j, loss M (cohort c E) R b f j := by
  let F := cohort c E
  have he (j : ι) : rk M (part F b j ∪ R) =
      loss M F R b f j + E.ncard + (part (R \ {f}) b j).ncard := by
    have ht : wall F R b f j ⊆ part F b j ∪ R := by
      rintro x (hx|hx)
      · exact .inl hx
      · exact .inr hx.1.1
    have hu := rk_mono M ht
    have hi := (hb j).indep.subset (wall_sub F R b f j)
    have hd : Disjoint (part F b j) (part (R \ {f}) b j) :=
      disjoint_left.mpr fun _ hx hy ↦ hr hy.1.1 hx.1
    have hv := rk_of_indep hi
    rw [wall,ncard_union_eq hd,show (part F b j).ncard = E.ncard from p.size j] at hv
    change rk M (wall F R b f j) = _ at hv
    unfold loss
    omega
  have hc := p.capacity R
  change _ ≤ ∑ j, rk M (part F b j ∪ R) at hc
  simp_rw [he] at hc
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← count_all,Finset.sum_const,
    Finset.card_univ,h.card,smul_eq_mul] at hc
  let K := targets E I
  have hsum : (∑ i ∈ K.toFinset, (rk M R - (part R c i).ncard)) +
      (R ∩ cohort c K).ncard = K.ncard * rk M R := by
    rw [count_rows,← Finset.sum_add_distrib]
    have he' (i : ι) := Nat.sub_add_cancel (h.onRows R i)
    simp_rw [he']
    rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card']
  have hc' := split_rows I hr
  have hr' := Set.ncard_diff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hf)
  rw [Set.ncard_singleton] at hr'
  change (∑ i ∈ K.toFinset, (rk M R - (part R c i).ncard)) < ∑ j, loss M F R b f j
  unfold K targets at *
  omega

omit [Fintype α] in
private lemma compress (K : Set ι) (q D : ι → ℕ) (H : ι → ι → Prop) (B : ℕ)
    (hb : 0 < B) (hK : ∀ j, B ≤ {i ∈ K | H i j}.ncard)
    (hr : ∀ i ∈ K, (∑ j, if H i j then D j else 0) ≤ B * q i) :
    (∑ j, D j) ≤ ∑ i ∈ K.toFinset, q i := by
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ j, ∑ i ∈ K.toFinset, if H i j then D j else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have he : (K.toFinset.filter (fun i ↦ H i j)).card = {i ∈ K | H i j}.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext i
        simp
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,he]
      exact Nat.mul_le_mul_right _ (hK j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i hi ↦ hr i (Set.mem_toFinset.mp hi)

/-- Each extra member in the marked basis is missing in at most B walls. -/
private lemma incidence (H : ι → Set α) (X : Set α) (B : ℕ)
    (h : ∀ x ∈ X, {j | x ∉ H j}.ncard ≤ B) :
    (∑ j, (X \ H j).ncard) ≤ B * X.ncard := by
  have he (j : ι) : (X \ H j).ncard =
      ∑ x ∈ X.toFinset, if x ∉ H j then 1 else 0 := by
    rw [← Finset.card_filter,Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ X.toFinset, B := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [← Finset.card_filter]
      have he : (Finset.univ.filter (fun j ↦ x ∉ H j)).card = {j | x ∉ H j}.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext
        simp
      rw [he]
      exact h _ (Set.mem_toFinset.mp hx)
    _ = _ := by simp [Set.ncard_eq_toFinset_card',Nat.mul_comm]

/-- An obstruction in at most B columns per input row and C input rows
per column cannot pay for the rank deficit when the remaining rows
number at least B+C. -/
lemma pressure (h : Input M c n) (p : Prefix M c b E I n)
    (hb : ∀ j, M.IsBase (fiber b j)) (hf : f ∈ R) (hr : R ⊆ (cohort c E)ᶜ)
    (B C : ℕ) (hB : 0 < B) (hk : B+C ≤ (E ∪ I)ᶜ.ncard)
    (hrow : ∀ i, {j | ¬ part R c i ⊆ M.closure (wall (cohort c E) R b f j)}.ncard ≤ B)
    (hcol : ∀ j, {i | ¬ part R c i ⊆ M.closure (wall (cohort c E) R b f j)}.ncard ≤ C) :
    False := by
  let F := cohort c E
  let K := targets E I
  let H j := M.closure (wall F R b f j)
  apply (pressure_lower h p hb hf hr).not_ge
  refine compress K (fun i ↦ rk M R - (part R c i).ncard) (loss M F R b f) (fun i j ↦ part R c i ⊆ H j) B hB ?_ ?_
  · intro j
    have hu : K ⊆ {i ∈ K | part R c i ⊆ H j} ∪ {i | ¬ part R c i ⊆ H j} := by
      intro i hi
      by_cases hh : part R c i ⊆ H j
      · exact .inl ⟨hi,hh⟩
      · exact .inr hh
    have hv := (ncard_le_ncard hu).trans (ncard_union_le _ _)
    have hs : {i | ¬ part R c i ⊆ H j}.ncard ≤ C := hcol j
    change B + C ≤ K.ncard at hk
    change B ≤ {i ∈ K | part R c i ⊆ H j}.ncard
    omega
  intro i _
  have hi : M.Indep (part R c i) := (h.base i).indep.subset fun _ h ↦ h.2
  obtain ⟨A,hA,hsub⟩ := hi.subset_isBasis_of_subset
    (show part R c i ⊆ R from fun _ h ↦ h.1) (by simp [h.ground])
  let X := A \ part R c i
  have hx : X.ncard = rk M R - (part R c i).ncard := by
    rw [rk,hA.eRk_eq_encard]
    exact Nat.eq_sub_of_add_eq (Set.ncard_diff_add_ncard_of_subset hsub)
  dsimp only
  rw [← hx]
  refine le_trans (Finset.sum_le_sum ?_) (incidence H X B ?_)
  · intro j _
    split
    · rename_i hj
      have hu : part F b j ∪ A ⊆ H j ∪ (X \ H j) := by
        rintro x (hx|hx)
        · exact .inl (M.subset_closure _ (by simp [h.ground]) (.inl hx))
        by_cases hh : x ∈ H j
        · exact .inl hh
        exact .inr ⟨⟨hx,fun hp ↦ hh (hj hp)⟩,hh⟩
      have hv := (rk_mono M hu).trans (rk_union_cap M _ _)
      have he : rk M (part F b j ∪ A) = rk M (part F b j ∪ R) := by
        rw [union_comm,union_comm (part F b j) R,rk,rk,hA.eRk_eq_eRk_union]
      rw [he,show rk M (H j) = rk M (wall F R b f j) from rk_closure _ _] at hv
      exact Nat.sub_le_iff_le_add'.mpr hv
    · exact Nat.zero_le _
  · intro x hx
    refine (ncard_le_ncard ?_).trans (hrow (c x))
    exact fun _ hh hu ↦ hh (hu ⟨hA.subset hx.1,rfl⟩)

end Rota.Concentrated
