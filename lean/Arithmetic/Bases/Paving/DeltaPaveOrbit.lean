import Arithmetic.Bases.Paving.DeltaPaveCounting

/-! Permute a chosen rectangular block of a placement, using one permutation per row. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {B : ι → Set α} {A A' A'' : ι → Fin n → α}
    {D I : Set ι} {L L' : Set (Fin n)} {j : Fin n}

def Off (D : Set ι) (L : Set (Fin n)) (A A' : ι → Fin n → α) : Prop :=
  ∀ i j, i ∉ D ∨ j ∉ L → A i j = A' i j

def orbit (B : ι → Set α) (D : Set ι) (L : Set (Fin n)) (A : ι → Fin n → α) :=
  {A' | Proper B A' ∧ Off D L A A'}

lemma Off.refl (A : ι → Fin n → α) : Off D L A A := fun _ _ _ ↦ rfl

lemma Off.symm (h : Off D L A A') : Off D L A' A := fun _ _ e ↦ (h _ _ e).symm

lemma Off.trans (h : Off D L A A') (h' : Off D L A' A'') : Off D L A A'' :=
  fun _ _ e ↦ (h _ _ e).trans (h' _ _ e)

lemma Off.mono (h : Off D L A A') (hi : D ⊆ I) (hl : L ⊆ L') : Off I L' A A' :=
  fun _ _ e ↦ h _ _ (e.imp (mt (fun h ↦ hi h)) (mt (fun h ↦ hl h)))

lemma Off.column_eq (h : Off D L A A') (hj : j ∉ L) : column A j = column A' j :=
  congrArg range (funext fun i ↦ h i j (.inr hj))

lemma Off.row_sub (h : Off D L A A') (hA : Proper B A) (hA' : Proper B A') (i : ι) :
    A i '' L ⊆ A' i '' L := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨l,_,he⟩ := (hA'.row i).surjOn (hA.mem i j)
  exact ⟨l,by_contra fun hl ↦ hl ((hA.inj i ((h i l (.inr hl)).trans he)).symm ▸ hj),he⟩

lemma Off.row_image (h : Off D L A A') (hA : Proper B A) (hA' : Proper B A') (i : ι) :
    A i '' L = A' i '' L :=
  (h.row_sub hA hA' i).antisymm (h.symm.row_sub hA' hA i)

def spread (D : Set ι) (L : Set (Fin n)) (p : D → Equiv.Perm L) (i : ι) :
    Equiv.Perm (Fin n) :=
  if hi : i ∈ D then Equiv.Perm.ofSubtype (p ⟨i,hi⟩) else 1

lemma spread_injective (D : Set ι) (L : Set (Fin n)) : Injective (spread D L) := by
  intro p q he
  funext i
  apply Equiv.Perm.ofSubtype_injective
  simpa [spread,i.property] using congrFun he i.val

lemma off_shuffle (A : ι → Fin n → α) (p : D → Equiv.Perm L) :
    Off D L A (shuffle A (spread D L p)) := by
  intro i j he
  by_cases hi : i ∈ D
  · have hj := he.resolve_left (not_not.mpr hi)
    simp [shuffle,spread,hi,Equiv.Perm.ofSubtype_apply_of_not_mem _ hj]
  simp [shuffle,spread,hi]

lemma Off.shuffle_eq (h : Off D L A A') (hA : Proper B A) (hA' : Proper B A') :
    ∃ p : D → Equiv.Perm L, shuffle A (spread D L p) = A' := by
  have hrs (i : ι) : BijOn (A i) L (A i '' L) := (hA.inj i).injOn.bijOn_image
  have hrt (i : ι) : BijOn (A' i) L (A i '' L) := by
    rw [h.row_image hA hA']
    exact (hA'.inj i).injOn.bijOn_image
  let p : D → Equiv.Perm L := fun i ↦
    ((hrt i).equiv _).trans ((hrs i).equiv _).symm
  refine ⟨p,?_⟩
  funext i j
  by_cases he : i ∉ D ∨ j ∉ L
  · exact ((off_shuffle A p) i j he).symm.trans (h i j he)
  push_neg at he
  simp only [shuffle,comp_apply,spread,dif_pos he.1,Equiv.Perm.ofSubtype_apply_of_mem _ he.2]
  exact congrArg Subtype.val (((hrs i).equiv _).apply_symm_apply
    (((hrt i).equiv _) ⟨j,he.2⟩))

variable [Fintype α] [Fintype ι]

omit [Fintype α] in
lemma Apart.orbit_card (H : Apart B) (hA : Proper B A) (D : Set ι) (L : Set (Fin n)) :
    (orbit B D L A).ncard = L.ncard.factorial ^ D.ncard := by
  have hb : BijOn (fun p ↦ Pave.shuffle A (spread D L p)) univ (orbit B D L A) := by
    refine ⟨fun p _ ↦ ⟨H.shuffle hA _,off_shuffle A p⟩,
      ((shuffle_injective hA).comp (spread_injective _ _)).injOn,?_⟩
    intro A' hh
    obtain ⟨p,he⟩ := hh.2.shuffle_eq hA hh.1
    exact ⟨p,mem_univ _,he⟩
  rw [← ncard_of_bijOn hb,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_perm,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

lemma Apart.orbit_upper (H : Apart B) {T : Set (ι → Fin n → α)} (D : Set ι)
    (L : Set (Fin n)) (h : ∀ A ∈ T, Proper B A) (ho : ∀ A ∈ T, ∀ A' ∈ T, Off D L A A') :
    T.ncard ≤ L.ncard.factorial ^ D.ncard := by
  by_cases ha : T.Nonempty
  · obtain ⟨A,hA⟩ := ha
    rw [← H.orbit_card (h A hA) D L]
    exact ncard_le_ncard fun A' hA' ↦ ⟨h _ hA',ho A hA A' hA'⟩
  rw [not_nonempty_iff_eq_empty.mp ha,ncard_empty]
  exact Nat.zero_le _

lemma Apart.orbit_compare (H : Apart B) {T Ω : Set (ι → Fin n → α)} (D : Set ι)
    (L : Set (Fin n)) (h : ∀ A ∈ T, Proper B A)
    (hΩ : ∀ A ∈ T, orbit B D L A ⊆ Ω) {b : ℕ}
    (ht : ∀ A ∈ Ω, (T ∩ orbit B D L A).ncard ≤ b) :
    T.ncard * L.ncard.factorial ^ D.ncard ≤ Ω.ncard * b := by
  have hh : {p : (ι → Fin n → α) × (ι → Fin n → α) | p.1 ∈ T ∧ p.2 ∈ orbit B D L p.1}.ncard =
      T.ncard * L.ncard.factorial ^ D.ncard := by
    rw [count_pairs]
    refine (Finset.sum_congr rfl (fun A hA ↦ H.orbit_card (h A (mem_toFinset.mp hA)) D L)).trans ?_
    rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card']
  rw [← hh]
  refine le_trans ?_ (pair_bound Ω (fun A ↦ T ∩ orbit B D L A) ht)
  refine ncard_le_ncard_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  rintro ⟨A,A'⟩ ⟨hA,hA'⟩
  exact ⟨hΩ A hA hA',hA,h A hA,hA'.2.symm⟩

end Rota.Delta.Pave
