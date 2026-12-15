import Arithmetic.Bases.Packing.RotaCoreGeometry

/-! Partial placements of exceptional rows, with distinct physical
points in each occupied column. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular

variable {α β ι : Type*} {p : α → β} {c b a : α → ι}
    {E W : Set ι} {D X : Set α} {i j : ι}

structure Piece (p : α → β) (c : α → ι) (E : Set ι) (D : Set α) (b : α → ι) : Prop where
  inside : D ⊆ cohort c E
  unique : ∀ x ∈ D, ∀ y ∈ D, b x = b y → c x = c y ∨ p x = p y → x = y

def used (D : Set α) (c b : α → ι) (i : ι) := b '' part D c i

lemma Piece.sorted (s : Piece p c E D b) : Sorted D c b :=
  fun x hx y hy he hc ↦ s.unique x hx y hy he (.inl hc)

lemma Piece.point (s : Piece p c E D b) (j : ι) : InjOn p (part D b j) :=
  fun x hx y hy he ↦ s.unique x hx.1 y hy.1 (hx.2.trans hy.2.symm) (.inr he)

lemma Piece.color (s : Piece p c E D b) (j : ι) : InjOn c (part D b j) :=
  fun x hx y hy he ↦ s.sorted x hx.1 y hy.1 (hx.2.trans hy.2.symm) he

lemma Piece.seats (s : Piece p c E D b) (i : ι) : InjOn b (part D c i) :=
  fun x hx y hy he ↦ s.sorted x hx.1 y hy.1 he (hx.2.trans hy.2.symm)

lemma Piece.size [Fintype ι] (s : Piece p c E D b) (j : ι) :
    (part D b j).ncard ≤ E.ncard :=
  Set.ncard_le_ncard_of_injOn c (fun _ hx ↦ s.inside hx.1) (s.color j)

lemma Piece.used_card (s : Piece p c E D b) (i : ι) :
    (used D c b i).ncard = (part D c i).ncard :=
  ncard_image_of_injOn (s.seats i)

lemma Piece.matches (s : Piece p c E D b) (h : X ⊆ D) : Piece p c E X b :=
  ⟨h.trans s.inside,fun x hx y hy ↦ s.unique x (h hx) y (h hy)⟩

lemma Piece.preserve (s : Piece p c E D b) (h : EqOn a b D) : Piece p c E D a :=
  ⟨s.inside,fun x hx y hy he ↦
    s.unique x hx y hy ((h hx).symm.trans (he.trans (h hy)))⟩

lemma Piece.merge (s : Piece p c E D b) (s' : Piece p c E X a) (hd : Disjoint D X)
    (h : ∀ x ∈ D, ∀ y ∈ X, b x = a y → c x ≠ c y ∧ p x ≠ p y) :
    ∃ w : α → ι, Piece p c E (D ∪ X) w ∧ EqOn w b D ∧ EqOn w a X := by
  let w x := if x ∈ D then b x else a x
  have hw : EqOn w b D := fun _ hx ↦ if_pos hx
  have ha : EqOn w a X := fun _ hx ↦ if_neg (disjoint_right.mp hd hx)
  refine ⟨w,⟨Set.union_subset s.inside s'.inside,?_⟩,hw,ha⟩
  rintro x (hx|hx) y (hy|hy) he hr
  · exact (s.preserve hw).unique x hx y hy he hr
  · obtain ⟨hc,hp⟩ := h x hx y hy ((hw hx).symm.trans (he.trans (ha hy)))
    exact (hr.elim hc hp).elim
  · obtain ⟨hc,hp⟩ := h y hy x hx ((hw hy).symm.trans (he.symm.trans (ha hx)))
    exact (hr.elim (fun he ↦ hc he.symm) (fun he ↦ hp he.symm)).elim
  · exact (s'.preserve ha).unique x hx y hy he hr

lemma used_mono (c : α → ι) (i : ι) (h : X ⊆ D) (he : EqOn b a X) :
    used X c a i ⊆ used D c b i := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨h hx.1,hx.2⟩,he hx.1⟩

lemma part_mono (j : ι) (h : X ⊆ D) (he : EqOn b a X) :
    part X a j ⊆ part D b j :=
  fun _ hx ↦ ⟨h hx.1,(he hx.1).trans hx.2⟩

lemma Piece.full_col [Fintype ι] (s : Piece p c E D b)
    (h : ∀ i ∈ E, j ∈ used D c b i) :
    (part D b j).ncard = E.ncard := by
  have he : E ⊆ c '' part D b j := by
    intro i hi
    obtain ⟨x,hx,hb⟩ := h i hi
    exact ⟨x,⟨hx.1,hb⟩,hx.2⟩
  exact le_antisymm (s.size j) ((ncard_le_ncard he).trans_eq
    (ncard_image_of_injOn (s.color j)))

lemma Piece.full [Fintype α] [Fintype ι] {M : Matroid α} {n : ℕ}
    (s : Piece p c E D b) (h : Input M c n) (hm : ∀ i ∈ E, Set.univ ⊆ used D c b i) :
    D = cohort c E := by
  refine Set.eq_of_subset_of_ncard_le s.inside ?_
  have he (j : ι) : (part D b j).ncard = E.ncard :=
    s.full_col (fun i hi ↦ hm i hi (mem_univ _))
  rw [h.count,Regular.total he,h.card,Nat.mul_comm]

variable [Fintype α] [Fintype ι]

/-- Hall with either spare choices or at most half the slots forbidden
at each endpoint of the bipartite graph. -/
lemma place_row (J : Set ι) (Y : Set α) (e : ℕ) (ok : ι → α → Prop)
    (hs : J.ncard ≤ Y.ncard)
    (hs' : J.ncard + e ≤ Y.ncard ∨ 2*e ≤ J.ncard)
    (hl : ∀ j ∈ J, {x ∈ Y | ¬ ok j x}.ncard ≤ e)
    (hr : ∀ x ∈ Y, {j ∈ J | ¬ ok j x}.ncard ≤ e) :
    ∃ f : J → α, Function.Injective f ∧ ∀ j, f j ∈ Y ∧ ok j (f j) := by
  let V (j : J) := {x ∈ Y | ok j x}.toFinset
  have hall (I : Finset J) : I.card ≤ (I.biUnion V).card := by
    obtain hI | ⟨j,hj⟩ := I.eq_empty_or_nonempty
    · simp [hI]
    have hi : I.card ≤ J.ncard := I.card_le_univ.trans_eq
      ((Nat.card_eq_fintype_card.symm).trans (Nat.card_coe_set_eq J))
    let X := (↑(I.biUnion V) : Set α)
    have hc : X.ncard = (I.biUnion V).card := ncard_coe_finset _
    have hv : Y ⊆ X ∪ {x ∈ Y | ¬ ok j x} := by
      intro x hx
      by_cases hu : ok j x
      · exact .inl (Finset.mem_biUnion.mpr ⟨j,hj,Set.mem_toFinset.mpr ⟨hx,hu⟩⟩)
      exact .inr ⟨hx,hu⟩
    have ht := (ncard_le_ncard hv).trans (ncard_union_le _ _)
    have hh := hl j j.property
    by_contra! hno
    have hlarge : e < I.card := by omega
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
      (show ¬ Y ⊆ X by intro h; have := ncard_le_ncard h; omega)
    have hb : Subtype.val '' (I : Set J) ⊆ {j ∈ J | ¬ ok j x} := by
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨k.property,fun h ↦ hx'
        (Finset.mem_biUnion.mpr ⟨k,hk,Set.mem_toFinset.mpr ⟨hx,h⟩⟩)⟩
    have hu := (ncard_le_ncard hb).trans (hr x hx)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at hu
    omega
  obtain ⟨f,hf,hu⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' V).mp hall
  exact ⟨f,hf,fun j ↦ by simpa [V] using hu j⟩

end Rota.Concentrated
