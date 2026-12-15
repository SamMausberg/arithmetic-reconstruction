import Arithmetic.Bases.Layers.DeltaLayerChain

/-!
# Universal prefixes along flags with uniform simplifications

Each supplied basis saturates the specified nested sets. The increments
and the permitted repetition of points in different rows are unrestricted.
-/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

def Saturates {α : Type*} (M : Matroid α) (F : ℕ → Set α) (m : ℕ) (X : Set α) :=
  ∀ k ≤ m, (X ∩ F k).ncard = dim M (F k)

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}

lemma Chain.adapt (h : Chain M F r) (hx : M.IsBase X) (hs : Saturates M F m X) :
    Adapted M F m (⋃ t : Fin m, activeLayer M F t) X := by
  have hh (k : ℕ) (hk : k ≤ m) : X ∩ F k ⊆ ⋃ t : Fin m, activeLayer M F t := by
    induction k with
    | zero =>
      have hn : (X ∩ F 0).ncard = 0 := (hs 0 hk).trans h.zero
      rw [(ncard_eq_zero (hx.finite.inter_of_left _)).mp hn]
      exact empty_subset _
    | succ k ih =>
      rintro x ⟨hX,hx'⟩
      by_cases he : x ∈ F k
      · exact ih (Nat.le_of_lt hk) ⟨hX,he⟩
      refine mem_iUnion.mpr ⟨⟨k,hk⟩,hx',?_⟩
      have hs' : dim M (X ∩ F k) = dim M (F k) :=
        (dim_indep (hx.indep.subset inter_subset_left)).trans (hs _ (Nat.le_of_lt hk))
      have hcl : F k ⊆ M.closure (X ∩ F k) := closure_of_dim (h.ground (Nat.le_of_lt hk))
        (by rw [union_eq_self_of_subset_left inter_subset_right,hs'])
      have hsub : X ∩ F k ⊆ X \ {x} :=
        fun _ hh ↦ ⟨hh.1,fun hh' ↦ he ((show _ = x from hh') ▸ hh.2)⟩
      exact fun hc ↦ hx.indep.notMem_closure_diff_of_mem hX
        (M.closure_mono hsub (Matroid.closure_subset_closure_of_subset_closure hcl hc))
  refine ⟨hx,?_,hs⟩
  exact fun _ hX ↦ hh m le_rfl ⟨hX,h.top.symm.subset (hx.subset_ground hX)⟩

variable [Fintype ι]

/-- Uniform layers always allow a single arrangement for every future basis
saturating the same flag. -/
theorem Chain.adapted_prefix (h : Chain M F r)
    (hu : ∀ t : Fin m, r t ≤ 2 ∨ UniformOver M (F t.val) (activeLayer M F t) (r t))
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (hs : ∀ i, Saturates M F m (B i)) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, M.IsBase Y → Saturates M F m Y → ∃ y : Fin (dim M M.E) → α,
        BijOn y univ Y ∧ ∀ j, M.IsBase (insert (y j) (column A j)) := by
  have hw (t : Fin m) : activeLayer M F t ⊆ activeLayer M F t := Subset.rfl
  obtain ⟨_,g,_⟩ := h.encode (h.nonempty (by omega)) hw (h.uniform hw hu)
  obtain ⟨A,ha,hc⟩ := g.adapted_prefix hn (fun i ↦ h.adapt (hb i) (hs i))
  exact ⟨A,ha,fun Y hy hY ↦ hc Y (h.adapt hy hY)⟩

/-- A modularity or known-class bound on each proper layer allows
an arbitrary final basis of the ambient matroid. -/
theorem Chain.universal_prefix (h : Chain M F r)
    (hu : ∀ t : Fin m, r t ≤ 2 ∨ UniformOver M (F t.val) (activeLayer M F t) (r t))
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, M.IsBase (B i))
    (hs : ∀ i, Saturates M F m (B i))
    (hc : ∀ t : Fin m, t.val + 1 < m →
      Narrow (r t) (point M (F t.val) '' (activeLayer M F t ∩ ⋃ i, B i)).ncard ∨
        Modular M F t) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin (dim M M.E) → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) := by
  refine h.general (W:=fun t ↦ activeLayer M F t) (fun _ ↦ Subset.rfl) hu hn
    (fun i ↦ h.adapt (hb i) (hs i)) ?_
  intro t
  rcases Nat.eq_or_lt_of_le t.isLt with he|he
  · exact .inr ⟨Subset.rfl,.inl he⟩
  exact (hc t he).imp_right (fun hm ↦ ⟨Subset.rfl,.inr hm⟩)

/-- Rank-one and rank-two increments require neither an additional
uniformity assumption nor any bound on the number of classes. -/
theorem small_flag (h : Chain M F r)
    (hl : ∀ t, r t ≤ 2) (hn : Fintype.card ι + 1 = dim M M.E)
    (hb : ∀ i, M.IsBase (B i)) (hs : ∀ i, Saturates M F m (B i)) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin (dim M M.E) → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) :=
  h.universal_prefix (fun t ↦ .inl (hl t)) hn hb hs (fun t _ ↦ .inl (.inl (hl t)))

end Rota.Delta.Layer
