import Arithmetic.Bases.Layers.DeltaLayerBlock

/-! Hall's inequalities add across the successive rank increments. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable {T₀ : ι → Slot r → α} {a : Slot r}

def known (B : ι → Set α) (c : α → β) (u : β → Fin m) (t : Fin m) :=
  part u (c '' ⋃ i, B i) t

/-- Each layer either has few known classes or witnesses all rank losses. -/
def Control (M : Matroid α) (F : ℕ → Set α) (r : Fin m → ℕ)
    (U : Set α) (c : α → β) (u : β → Fin m) (B : ι → Set α) :=
  ∀ t, Narrow (r t) (known B c u t).ncard ∨ Detect M F t (part (u ∘ c) U t)

def subfamily (J : Set (Slot r)) (t : Fin m) := {j : Fin (r t) | (⟨t,j⟩ : Slot r) ∈ J}

lemma card_groups (J : Set (Slot r)) : ∑ t, (subfamily J t).ncard = J.ncard := by
  rw [← part_card Sigma.fst (Set.toFinite J)]
  refine Finset.sum_congr rfl fun t _ ↦ card (f:=Sigma.mk (β:=fun s ↦ Fin (r s)) t) ?_
  refine ⟨fun _ h ↦ ⟨h,rfl⟩,(mk_inj t).injOn,?_⟩
  rintro ⟨s,j⟩ ⟨hj,hs⟩
  change s = t at hs
  subst s
  exact ⟨j,hj,rfl⟩

variable [Fintype ι]

lemma Placed.tested (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i)) (t : Fin m) :
    Tested M F t (part (u ∘ c) U t) c (known B c u t) (fun j ↦ labels T₀ ⟨t,j⟩)
      (slice u (group (fun i ↦ c ∘ T₀ i) t) t) := by
  refine ⟨fun j ↦ h.gap g hn hb ⟨t,j⟩,?_,h.plan.good _,h.plan.normal _,?_⟩
  · intro j x hx
    rw [trace_proj]
    exact h.trace g hn hb ⟨t,j⟩ hx
  intro j
  rw [trace_proj]
  refine part_mono (image_mono ?_)
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨i,(h.row i).mapsTo (mem_univ _)⟩

lemma Placed.ready (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i))
    (hc : Control M F r U c u B) (J : Set (Slot r)) (hs : S ⊆ M.E)
    (hj : ∀ a ∈ J, S ⊆ M.closure (labels T₀ a)) :
    dim M S + J.ncard ≤ dim M M.E := by
  have hstep (t : Fin m) : dim M (F t.val ∪ S) + (subfamily J t).ncard
      ≤ dim M (F (t.val+1) ∪ S) := by
    have ht := h.tested g hn hb t
    have ha (j : Fin (r t)) (he : j ∈ subfamily J t) :=
      hj (⟨t,j⟩ : Slot r) he
    rcases hc t with h'|h'
    · have hw : (known B c u t).Finite :=
        ((finite_iUnion (fun i ↦ (hb i).base.finite)).image c).subset part_sub
      have hh : known B c u t ⊆ c '' part (u ∘ c) U t := by
        rw [image_part]
        exact part_mono (image_mono (iUnion_subset fun i ↦ (hb i).used))
      exact g.private_bound ht hw hh h' hs ha
    exact g.detect_bound ht h' hs ha
  have he := telescope_ge (fun k ↦ dim M (F k ∪ S)) hstep
  simpa only [g.bottom,g.end_rank,card_groups] using he

lemma Placed.complete (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i))
    (hc : Control M F r U c u B) (hy : M.IsBase Y) :
    ∃ y : Slot r → α, BijOn y univ Y ∧
      ∀ a, M.IsBase (insert (y a) (labels T₀ a)) := by
  letI : Finite Y := finite_coe_iff.mpr hy.finite
  letI : Nonempty Y :=
    (nonempty_of_ncard_ne_zero (show Y.ncard ≠ 0 by rw [dim_base hy]; omega)).to_subtype
  let e : Y → α := Subtype.val
  let D := fun a ↦ e ⁻¹' M.closure (labels T₀ a)
  have he : BijOn e univ Y :=
    ⟨fun y _ ↦ y.property,Subtype.val_injective.injOn,fun x hx ↦ ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  have hy' : (univ : Set Y).ncard = dim M M.E := (card he).trans (dim_base hy)
  have hc' : (univ : Set (Slot r)).ncard = (univ : Set Y).ncard := by
    rw [hy',g.rank,ncard_univ,Nat.card_eq_fintype_card,slot_card]
  have hh : ∀ J ⊆ (univ : Set (Slot r)), ∀ S ⊆ (univ : Set Y),
      (∀ a ∈ J, S ⊆ D a) → S.ncard + J.ncard ≤ (univ : Set Y).ncard := by
    intro J _ S _ hs
    have hsub : e '' S ⊆ Y := fun _ hx ↦ by obtain ⟨y,_,rfl⟩ := hx; exact y.property
    rw [hy',← ncard_image_of_injective _ (show Injective e from Subtype.val_injective),
      ← dim_indep (hy.indep.subset hsub)]
    refine h.ready g hn hb hc J (hsub.trans hy.subset_ground) ?_
    rintro a ha _ ⟨x,hx,rfl⟩
    exact hs a ha hx
  obtain ⟨y,hY,hc'⟩ := avoid_rectangle hc' hh
  refine ⟨e ∘ y,he.comp hY,?_⟩
  intro a
  have hf : (labels T₀ a).Finite := finite_range _
  apply base_of_dim (hf.insert _) _ (insert_size hn _ _ _)
  rw [dim_insert (show (e ∘ y) a ∈ M.E \ M.closure (labels T₀ a)
    from ⟨hy.subset_ground (y a).property,hc' a (mem_univ _)⟩)]
  exact (h.gap g hn hb a).rank

theorem Geometry.universal_prefix (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i))
    (hc : Control M F r U c u B) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin (dim M M.E) → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) := by
  obtain ⟨T,h⟩ := g.place hn hb
  exact h.reindex g (fun _ ↦ h.complete g hn hb hc)

end Rota.Delta.Layer
