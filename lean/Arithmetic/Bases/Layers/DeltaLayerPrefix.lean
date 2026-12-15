import Arithmetic.Bases.Layers.DeltaLayerSpan

/-! The same arrangement accepts all adapted final bases. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

structure Placed {α β ι : Type*} {m : ℕ} (r : Fin m → ℕ) (c : α → β) (u : β → Fin m)
    (B : ι → Set α) (T : ι → Slot r → α) : Prop where
  row : ∀ i, BijOn (T i) univ (B i)
  plan : Plan u r (fun i ↦ c '' B i) (fun i ↦ c ∘ T i)

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable {T₀ : ι → Slot r → α} {a : Slot r}

lemma lift_code {κ : Type*} {f : κ → β} (hc : InjOn c S) (hf : BijOn f univ (c '' S)) :
    ∃ y : κ → α, BijOn y univ S ∧ c ∘ y = f := by
  choose y hy he using fun i ↦ (show ∃ x ∈ S, c x = f i from hf.mapsTo (mem_univ i))
  refine ⟨y,⟨fun i _ ↦ hy i,?_,?_⟩,funext he⟩
  · exact fun i hi j hj h ↦ hf.injOn hi hj ((he i).symm.trans
      ((congrArg c h).trans (he j)))
  intro x hx
  obtain ⟨i,hi,hh⟩ := hf.surjOn (mem_image_of_mem c hx)
  exact ⟨i,hi,hc (hy i) hx ((he i).trans hh)⟩

lemma labels_proj (c : α → β) (T : ι → Slot r → α) (a : Slot r) :
    labels (fun i ↦ c ∘ T i) a = c '' labels T a := by
  rw [labels,labels,← range_comp]
  rfl

lemma trace_proj (c : α → β) (u : β → Fin m) (T : ι → Slot r → α) (t : Fin m)
    (j : Fin (r t)) :
    slice u (group (fun i ↦ c ∘ T i) t) t j = part u (c '' labels T ⟨t,j⟩) t := by
  rw [← labels_proj]
  rfl

lemma Placed.quota (h : Placed r c u B T₀) (a : Slot r) (s : Fin m) :
    (part u (c '' labels T₀ a) s).ncard = Layer.quota r a.1 s := by
  rw [← labels_proj]
  exact h.plan.count a s

omit [M.RankFinite] in
lemma Placed.used (h : Placed r c u B T₀) (hb : ∀ i, Adapted M F m U (B i)) (a : Slot r) :
    labels T₀ a ⊆ U := by
  rintro _ ⟨i,rfl⟩
  exact (hb i).used ((h.row i).mapsTo (mem_univ _))

variable [Fintype ι]

lemma Geometry.place (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i)) :
    ∃ T, Placed r c u B T := by
  obtain ⟨A,h⟩ := plan g.pos (hn.trans g.rank) (fun i ↦ g.code (hb i))
  choose T hT he using fun i ↦ lift_code (g.inj (hb i)) (h.row i)
  exact ⟨T,hT,by rw [show (fun i ↦ c ∘ T i) = A from funext he]; exact h⟩

omit [M.RankFinite] in
lemma col_size (hn : Fintype.card ι + 1 = dim M M.E) (T : ι → Slot r → α)
    (a : Slot r) : (labels T a).ncard + 1 ≤ dim M M.E := by
  have hh := ncard_image_le (f:=fun i ↦ T i a) (Set.toFinite univ)
  rw [image_univ,ncard_univ,Nat.card_eq_fintype_card] at hh
  exact (Nat.add_le_add_right hh 1).trans_eq hn

omit [M.RankFinite] in
lemma insert_size (hn : Fintype.card ι + 1 = dim M M.E) (T : ι → Slot r → α)
    (a : Slot r) (x : α) : (insert x (labels T a)).ncard ≤ dim M M.E :=
  (ncard_insert_le x _).trans (col_size hn T a)

lemma Placed.gap (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i)) (a : Slot r) :
    Gap M F (labels T₀ a) a.1 :=
  g.gap (h.used hb _) (finite_range _) (h.quota a) (col_size hn _ _)

lemma Placed.trace (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i))
    (a : Slot r) (hx : x ∈ part (u ∘ c) U a.1) :
    x ∈ M.closure (labels T₀ a) ↔ c x ∈ part u (c '' labels T₀ a) a.1 :=
  g.trace (h.used hb _) (finite_range _) (by rw [h.quota,Layer.quota,if_pos rfl])
    (h.gap g hn hb a) hx

lemma Placed.adapted (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i))
    (hy : Adapted M F m U Y) :
    ∃ y : Slot r → α, BijOn y univ Y ∧
      ∀ a, M.IsBase (insert (y a) (labels T₀ a)) := by
  obtain ⟨f,hf,hh⟩ := h.plan.complete g.pos (g.code hy)
  obtain ⟨y,hy',he⟩ := lift_code (g.inj hy) hf
  refine ⟨y,hy',?_⟩
  intro a
  have hs : insert (y a) (labels T₀ a) ⊆ U :=
    insert_subset (hy.used (hy'.mapsTo (mem_univ _))) (h.used hb _)
  have hf' := (show (labels T₀ a).Finite from finite_range _).insert (y a)
  apply base_of_dim hf' _ (insert_size hn _ _ _)
  refine g.fill hs hf' ?_
  rw [image_insert_eq,← labels_proj,show c (y a) = f a from congrFun he a]
  exact (hh a).2.2

omit [M.RankFinite] [Fintype ι] in
lemma Placed.reindex {P : Set α → Prop} (h : Placed r c u B T₀) (g : Geometry M F r U c u)
    (hP : ∀ Y, P Y → ∃ y : Slot r → α, BijOn y univ Y ∧
      ∀ a, M.IsBase (insert (y a) (labels T₀ a))) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, P Y → ∃ y : Fin (dim M M.E) → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) := by
  let e := (Fintype.equivFinOfCardEq ((slot_card r).trans g.rank.symm)).symm
  have he : BijOn e univ univ := e.bijOn (fun _ ↦ iff_of_true trivial trivial)
  refine ⟨fun i ↦ T₀ i ∘ e,fun i ↦ (h.row i).comp he,?_⟩
  intro Y hy
  obtain ⟨y,hb,hc⟩ := hP Y hy
  exact ⟨y ∘ e,hb.comp he,fun j ↦ hc (e j)⟩

theorem Geometry.adapted_prefix (g : Geometry M F r U c u)
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m U (B i)) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, Adapted M F m U Y → ∃ y : Fin (dim M M.E) → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) := by
  obtain ⟨T,h⟩ := g.place hn hb
  exact h.reindex g (fun _ ↦ h.adapted g hn hb)

end Rota.Delta.Layer
