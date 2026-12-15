import Arithmetic.Bases.Packing.RotaCoreFill

/-! Two groups of columns, one to distribute atypical points and
one to protect the eventual contraction. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular

variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c b a : α → ι} {E A I : Set ι} {U : Set β}
    {D : Set α} {n d t q : ℕ}

structure Near (p : α → β) (c : α → ι) (U : Set β) (E : Set ι) (n d t : ℕ) : Prop where
  pos : 1 ≤ d
  small : 1000 * (E.ncard + d + (n - U.ncard)) ≤ t
  tiny : 100*t ≤ n
  frequent : ∀ z ∈ U, n ≤ (fiber p z).ncard + t
  exceptional : ∀ i ∈ E, t < (part (p ⁻¹' Uᶜ) c i).ncard
  ordinary : ∀ i ∉ E, (part (p ⁻¹' Uᶜ) c i).ncard ≤ t

structure Groups (E I A : Set ι) (n t : ℕ) : Prop where
  wi : I.ncard = n / 3
  wa : A.ncard = t / 2
  separate : Disjoint E I
  apart : Disjoint A (E ∪ I)

structure Initial (p : α → β) (c : α → ι) (U : Set β) (E A : Set ι)
    (D : Set α) (a : α → ι) : Prop where
  piece : Piece p c E D a
  slots : ∀ x ∈ D, a x ∈ A
  outside : ∀ x ∈ D, p x ∉ U
  complete : ∀ i ∈ E, A ⊆ used D c a i

omit [Fintype α] in
lemma Near.groups (s : Near p c U E n d t) (hι : Fintype.card ι = n) :
    ∃ I A, Groups E I A n t := by
  have he := Set.ncard_add_ncard_compl E
  rw [Nat.card_eq_fintype_card,hι] at he
  have := s.small
  have := s.tiny
  obtain ⟨I,hi,hwi⟩ := Set.exists_subset_card_eq (show n / 3 ≤ Eᶜ.ncard by omega)
  have hh := Set.ncard_add_ncard_compl (E ∪ I)
  rw [Nat.card_eq_fintype_card,hι] at hh
  have := ncard_union_le E I
  obtain ⟨A,ha,hwa⟩ := Set.exists_subset_card_eq (show t / 2 ≤ (E ∪ I)ᶜ.ncard by omega)
  exact ⟨I,A,hwi,hwa,Set.disjoint_left.mpr (fun _ he hi' ↦ hi hi' he),
    Set.disjoint_left.mpr (fun _ ha' he ↦ ha ha' he)⟩

lemma Input.clean (h : Input M c n) (g : Geometry M p n d) : Clean p c :=
  fun i ↦ g.inj (h.base i).indep

lemma Near.initial (s : Near p c U E n d t) (hp : Clean p c) (r : Groups E I A n t) :
    ∃ D a, Initial p c U E A D a := by
  have hs : Piece p c E ∅ c := ⟨empty_subset _,fun _ hx ↦ hx.elim⟩
  have hr (i) (hi : i ∈ E) : Room c c E A ∅ (p ⁻¹' Uᶜ) i := by
    have he : used ∅ c c i = ∅ := by simp [used,part]
    unfold Room
    rw [he,diff_empty,diff_empty]
    have := s.exceptional i hi
    have := s.small
    have := r.wa
    exact ⟨by omega,.inl (by omega)⟩
  obtain ⟨D,a,hD,_,_,hx,hf⟩ := hs.fill hp hr Set.Subset.rfl
  exact ⟨D,a,hD,fun x hi ↦ (hx x ⟨hi,notMem_empty x⟩).2.2,
    fun x hi ↦ (hx x ⟨hi,notMem_empty x⟩).2.1,hf⟩

lemma Initial.card (h : Initial p c U E A D a) : D.ncard = A.ncard * E.ncard := by
  have hu : D ∩ cohort a A = D := inter_eq_self_of_subset_left (fun x hx ↦ h.slots x hx)
  calc
    _ = ∑ j ∈ A.toFinset, (part D a j).ncard := by rw [← count_rows,hu]
    _ = ∑ _j ∈ A.toFinset, E.ncard := by
      refine Finset.sum_congr rfl fun j hj ↦ h.piece.full_col ?_
      exact fun i hi ↦ h.complete i hi (Set.mem_toFinset.mp hj)
    _ = _ := by simp [Set.ncard_eq_toFinset_card']

omit [Fintype α] in
lemma Initial.row (h : Initial p c U E A D a) (i : ι) :
    (part D c i).ncard ≤ A.ncard := by
  rw [← h.piece.used_card i]
  exact Set.ncard_le_ncard (Set.image_subset_iff.mpr fun x hx ↦ h.slots x hx.1)

lemma Piece.finish (h : Input M c n) (hp : Clean p c) (s : Piece p c E D b)
    (hs : ∀ i ∈ E, (part D c i).ncard + 2*E.ncard ≤ n) :
    ∃ a, Piece p c E (cohort c E) a ∧ EqOn a b D := by
  have hr (i) (hi : i ∈ E) : Room c b E Set.univ D Set.univ i := by
    have he : part (Set.univ \ D) c i = fiber c i \ part D c i := by
      ext
      simp [fiber,part]
      tauto
    have hu := ncard_diff_add_ncard_of_subset
      (show part D c i ⊆ fiber c i from fun _ h ↦ h.2)
    rw [h.rows i] at hu
    have hv := ncard_diff_add_ncard_of_subset
      (show used D c b i ⊆ Set.univ from subset_univ _)
    rw [s.used_card,Set.ncard_univ,Nat.card_eq_fintype_card,h.card] at hv
    unfold Room
    rw [he]
    have := hs i hi
    exact ⟨by omega,.inr (by omega)⟩
  obtain ⟨X,a,hX,_,he,_,hu⟩ := s.fill hp hr Set.Subset.rfl
  exact ⟨a,hX.full h hu ▸ hX,he⟩

end Rota.Concentrated
