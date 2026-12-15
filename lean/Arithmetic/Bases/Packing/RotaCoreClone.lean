import Arithmetic.Bases.Packing.RotaCorePrefix
import Arithmetic.Bases.Packing.RotaCoreTriangle
import Arithmetic.Bases.Exceptional.RotaSmallComplete

/-!
# Separating exceptional occurrences in the incidence graph

The second coordinate records whether a label belongs to an exceptional
row. It permits all exceptional occurrences to be marked as fixed even
when an ordinary row contains the same physical point.
-/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular Triangle
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c b : α → ι} {E : Set ι}
    {F : Set α} {U : Set β} {n d t : ℕ}

def splitPoint (p : α → β) (F : Set α) (x : α) : β × Bool := (p x,decide (x ∈ F))
def tags (U : Set β) : Set (β × Bool) := {z | z.2 = true ∨ z.1 ∉ U}

omit [Fintype α] [Fintype ι] in
lemma tagged_iff (p : α → β) (U : Set β) (F : Set α) (x : α) :
    splitPoint p F x ∈ tags U ↔ x ∈ F ∨ p x ∉ U := by
  simp [splitPoint,tags]

omit [Fintype α] [Fintype ι] in
lemma ordinary_tag {z : β × Bool} (hz : z ∉ tags U) :
    z.1 ∈ U ∧ z.2 = false := by
  simp [tags] at hz
  exact ⟨hz.2,hz.1⟩

omit [Fintype α] [Fintype ι] in
lemma ordinary_card [Fintype β] (U : Set β) :
    Fintype.card ((tags U)ᶜ : Set (β × Bool)) = U.ncard := by
  let Z := (tags U)ᶜ
  have he : Prod.fst '' Z = U := by
    ext z
    exact ⟨fun ⟨_,hx,he⟩ ↦ he ▸ (ordinary_tag hx).1,
      fun hz ↦ ⟨(z,false),by simp [Z,tags,hz],rfl⟩⟩
  have hi : InjOn Prod.fst Z := fun _ hx _ hy he ↦ Prod.ext he
    ((ordinary_tag hx).2.trans (ordinary_tag hy).2.symm)
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact (ncard_image_of_injOn hi).symm.trans (congrArg Set.ncard he)

omit [Fintype ι] in
lemma split_seats (g : Geometry M p n d) (hr : M.eRank = n)
    (hb : ∀ j, M.IsBase (fiber b j)) (F : Set α) : Small.Seats (splitPoint p F) b n := by
  refine ⟨fun j ↦ base_size hr (hb j),?_⟩
  intro x y he hp
  exact g.inj (hb (b y)).indep he rfl (congrArg Prod.fst hp)

omit [Fintype α] [Fintype ι] in
lemma split_sorted (hT : Sorted (outer p U (cohort c E)) c b)
    (hE : Sorted (cohort c E) c b) :
    Small.Seated (tags U) (splitPoint p (cohort c E)) c b := by
  intro x hx y hy he hb
  rw [tagged_iff] at hx hy
  have he' : x ∈ cohort c E ↔ y ∈ cohort c E := by simp [cohort,he]
  by_cases h : x ∈ cohort c E
  · exact hE x h y (he'.mp h) hb he
  have h' := mt he'.mpr h
  exact hT x ⟨h,hx.resolve_left h⟩ y ⟨h',hy.resolve_left h'⟩ hb he

lemma vacancies {Z : Type*} (T : Set Z) (q : α → Z) (c b : α → ι) (i : ι)
    (S : Set α) (hs : ∀ x, q x ∈ T → c x = i → x ∈ S) :
    Fintype.card ι ≤ {j | ¬ Small.filled T q c b i j}.ncard + (part S c i).ncard := by
  have hu : {j | Small.filled T q c b i j} ⊆ b '' part S c i := by
    rintro j ⟨x,hx,hi,hj⟩
    exact ⟨x,⟨hs x hx hi,hi⟩,hj⟩
  have hv := le_trans (ncard_le_ncard hu) ncard_image_le
  have he := Set.ncard_add_ncard_compl {j | Small.filled T q c b i j}
  rw [Nat.card_eq_fintype_card] at he
  change Fintype.card ι ≤ {j | Small.filled T q c b i j}ᶜ.ncard + _
  omega

omit [Fintype α] in
lemma frozen_vacant (h : Input M c n) (hE : Sorted (cohort c E) c b)
    (p : α → β) (U : Set β) (i j : ι)
    (ha : ¬ Small.filled (tags U) (splitPoint p (cohort c E)) c b i j) :
    i ∈ Eᶜ := by
  intro hi
  have hl (x : α) (hx : x ∈ fiber c i) : x ∈ cohort c E :=
    (show c x ∈ E from (show c x = i from hx).symm ▸ hi)
  have hb : InjOn b (fiber c i) :=
    fun x hx y hy he ↦ hE x (hl x hx) y (hl y hy) he
      ((show c x = i from hx).trans (show c y = i from hy).symm)
  have he : b '' fiber c i = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_image_of_injOn hb,h.rows,Set.ncard_univ,Nat.card_eq_fintype_card,h.card]
  obtain ⟨x,hx,he⟩ := (show j ∈ b '' fiber c i by rw [he]; exact mem_univ _)
  exact ha ⟨x,(tagged_iff _ _ _ _).mpr (.inl (hl x hx)),hx,he⟩

omit [Fintype α] [Fintype ι] in
lemma frozen_point (z : ((tags U)ᶜ : Set (β × Bool))) (i : ι)
    (ha : z.val ∈ splitPoint p (cohort c E) '' fiber c i) : i ∈ Eᶜ := by
  rintro hi
  obtain ⟨x,hx,he⟩ := ha
  have hh : x ∈ cohort c E := (show c x ∈ E from (show c x = i from hx).symm ▸ hi)
  exact z.property (he ▸ (tagged_iff _ _ _ _).mpr (.inl hh))

lemma split_common (h : Input M c n) (g : Geometry M p n d)
    (s : Near p c U E n d t) (z : ((tags U)ᶜ : Set (β × Bool))) :
    n ≤ (fiber (splitPoint p (cohort c E)) z.val).ncard + 5*t := by
  have hz := ordinary_tag z.property
  have hs : part (cohort c Eᶜ) p z.val.1 ⊆ fiber (splitPoint p (cohort c E)) z.val := by
    intro x hx
    apply Prod.ext hx.2
    have hh : x ∉ cohort c E := hx.1
    simp [splitPoint,hh,hz.2]
  have hv := (row_frequency h g s Eᶜ hz.1).trans (ncard_le_ncard hs)
  have he := ncard_add_ncard_compl E
  rw [Nat.card_eq_fintype_card,h.card] at he
  have := s.small
  omega

end Rota.Concentrated
