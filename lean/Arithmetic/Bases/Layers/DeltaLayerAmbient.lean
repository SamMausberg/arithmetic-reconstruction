import Arithmetic.Bases.Layers.DeltaLayerRank

/-! An arbitrary finite-rank matroid, a nested sequence, and uniform layer classes. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

/-- On the active labels of each layer, the contraction by all lower
levels is uniform after identifying the parallel classes given by c.
No restriction on the contracted matroid outside this layer is needed. -/
structure Geometry {α β : Type*} {m : ℕ} (M : Matroid α) (F : ℕ → Set α)
    (r : Fin m → ℕ) (U : Set α) (c : α → β) (u : β → Fin m) : Prop where
  monotone : Monotone F
  zero : dim M (F 0) = 0
  top : F m = M.E
  pos : ∀ t, 0 < r t
  step : ∀ t : Fin m, dim M (F (t.val + 1)) = dim M (F t.val) + r t
  active : ∀ t : Fin m, part (u ∘ c) U t ⊆ F (t.val + 1) \ F t.val
  uniform : ∀ t : Fin m, ∀ X ⊆ part (u ∘ c) U t, X.Finite →
    dim M (F t.val ∪ X) = dim M (F t.val) + min (c '' X).ncard (r t)

/-- An adapted basis uses only active labels and saturates each set of the flag. -/
structure Adapted {α : Type*} (M : Matroid α) (F : ℕ → Set α) (m : ℕ)
    (U X : Set α) : Prop where
  base : M.IsBase X
  used : X ⊆ U
  sizes : ∀ k ≤ m, (X ∩ F k).ncard = dim M (F k)

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}

omit [M.RankFinite] in
lemma Geometry.ground (g : Geometry M F r U c u) {k : ℕ} (hk : k ≤ m) : F k ⊆ M.E :=
  (g.monotone hk).trans g.top.subset

omit [M.RankFinite] in
lemma Geometry.used (g : Geometry M F r U c u) : U ⊆ M.E := by
  intro x hx
  exact g.ground (u (c x)).isLt (g.active _ ⟨hx,rfl⟩).1

omit [M.RankFinite] in
lemma Geometry.rank (g : Geometry M F r U c u) : dim M M.E = ∑ t, r t := by
  have h := telescope_eq (fun k ↦ dim M (F k)) g.step
  simpa only [g.top,g.zero,zero_add] using h

omit [M.RankFinite] in
lemma Geometry.level (g : Geometry M F r U c u) (t : Fin m) (hx : X ⊆ U) :
    part (u ∘ c) X t = (X ∩ F (t.val+1)) \ (X ∩ F t.val) := by
  ext x
  constructor
  · intro h
    have ht := g.active t (part_mono hx h)
    exact ⟨⟨h.1,ht.1⟩,fun hn ↦ ht.2 hn.2⟩
  rintro ⟨⟨hX,hx'⟩,hn⟩
  have ht := g.active ((u ∘ c) x) ⟨hx hX,rfl⟩
  refine ⟨hX,Fin.ext ?_⟩
  rcases lt_trichotomy ((u ∘ c) x).val t.val with hl|he|hl
  · exact (hn ⟨hX,g.monotone hl ht.1⟩).elim
  · exact he
  exact (ht.2 (g.monotone hl hx')).elim

lemma image_part {γ : Type*} (v : β → γ) (c : α → β) (X : Set α) (s : γ) :
    c '' part (v ∘ c) X s = part v (c '' X) s := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
  rintro ⟨⟨x,hx,rfl⟩,he⟩
  exact ⟨x,⟨hx,he⟩,rfl⟩

lemma Geometry.block_size (g : Geometry M F r U c u) (h : Adapted M F m U X) (t : Fin m) :
    (part (u ∘ c) X t).ncard = r t := by
  have hs : X ∩ F t.val ⊆ X ∩ F (t.val+1) :=
    inter_subset_inter_right _ (g.monotone (Nat.le_succ _))
  have hh := ncard_diff_add_ncard_of_subset hs (h.base.finite.inter_of_left _)
  rw [← g.level t h.used,h.sizes _ t.isLt,h.sizes _ t.isLt.le,g.step] at hh
  omega

lemma Geometry.code (g : Geometry M F r U c u) (h : Adapted M F m U X) (t : Fin m) :
    (part u (c '' X) t).ncard = r t := by
  rw [← image_part]
  have hs : X ∩ F (t.val+1) ⊆ F t.val ∪ part (u ∘ c) X t := by
    rw [g.level t h.used]
    intro x hx
    by_cases he : x ∈ F t.val
    · exact .inl he
    exact .inr ⟨hx,fun hh ↦ he hh.2⟩
  have hf : (part (u ∘ c) X t).Finite := h.base.finite.subset part_sub
  have ht := dim_mono M hs
  rw [dim_indep (h.base.indep.subset inter_subset_left),h.sizes _ t.isLt,g.step,
    g.uniform _ _ (part_mono h.used) hf] at ht
  have hc := ncard_image_le (f:=c) hf
  rw [g.block_size h t] at hc
  omega

lemma Geometry.inj (g : Geometry M F r U c u) (h : Adapted M F m U X) : InjOn c X := by
  refine injOn_of_ncard_image_eq ?_ h.base.finite
  rw [← part_card u (h.base.finite.image c),dim_base h.base,g.rank]
  exact Finset.sum_congr rfl (fun t _ ↦ g.code h t)

end Rota.Delta.Layer
