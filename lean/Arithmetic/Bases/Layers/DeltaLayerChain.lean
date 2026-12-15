import Arithmetic.Bases.Layers.DeltaLayerClasses

/-! Encode a sequence of uniform restrictions by the intrinsic parallel classes. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

structure Chain {α : Type*} {m : ℕ} (M : Matroid α) (F : ℕ → Set α) (r : Fin m → ℕ) : Prop where
  monotone : Monotone F
  zero : dim M (F 0) = 0
  top : F m = M.E
  pos : ∀ t, 0 < r t
  step : ∀ t : Fin m, dim M (F (t.val + 1)) = dim M (F t.val) + r t

def activeLayer {α : Type*} {m : ℕ} (M : Matroid α) (F : ℕ → Set α) (t : Fin m) :=
  F (t.val+1) \ M.closure (F t.val)

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable {W : Fin m → Set α}

section Encoding
omit [M.RankFinite]

lemma Chain.ground (h : Chain M F r) {k : ℕ} (hk : k ≤ m) : F k ⊆ M.E :=
  (h.monotone hk).trans h.top.subset

lemma Chain.nonempty (h : Chain M F r) (hp : 0 < dim M M.E) : 0 < m := by
  by_contra! hm
  have ht := h.top
  rw [Nat.eq_zero_of_le_zero hm] at ht
  have hh := h.zero
  rw [ht] at hh
  omega

lemma Chain.levels (h : Chain M F r) (hw : ∀ t, W t ⊆ activeLayer M F t)
    (hx : x ∈ W t) (hx' : x ∈ W s) : t = s := by
  have he (v : Fin m) := M.subset_closure _ (h.ground v.isLt.le)
  apply Fin.ext
  rcases lt_trichotomy t.val s.val with h'|h'|h'
  · exact ((hw s hx').2 (he s (h.monotone h' (hw t hx).1))).elim
  · exact h'
  exact ((hw t hx).2 (he t (h.monotone h' (hw s hx').1))).elim

lemma Chain.encode (h : Chain M F r) (hm : 0 < m)
    (hw : ∀ t, W t ⊆ activeLayer M F t) (hu : ∀ t : Fin m, UniformOver M (F t.val) (W t) (r t)) :
    ∃ c : α → Fin m × Set α, Geometry M F r (⋃ t, W t) c Prod.fst ∧
      (∀ t, part (Prod.fst ∘ c) (⋃ s, W s) t = W t) ∧
      ∀ t (X : Set α), X ⊆ W t → (c '' X).ncard = (point M (F t.val) '' X).ncard := by
  let U := ⋃ t, W t
  have he (x : α) : ∃ t, x ∈ U → x ∈ W t := by
    by_cases hx : x ∈ U
    · obtain ⟨t,ht⟩ := mem_iUnion.mp hx
      exact ⟨t,fun _ ↦ ht⟩
    exact ⟨⟨0,hm⟩,fun h ↦ (hx h).elim⟩
  choose l hl using he
  let c := fun x ↦ (l x,point M (F (l x).val) x)
  have ht (t : Fin m) (x : α) (hx : x ∈ W t) : l x = t :=
    h.levels hw (hl x (mem_iUnion.mpr ⟨t,hx⟩)) hx
  have hp (t : Fin m) : part (Prod.fst ∘ c) U t = W t := by
    ext x
    constructor
    · intro hx
      exact (show l x = t from hx.2) ▸ hl x hx.1
    exact fun hx ↦ ⟨mem_iUnion.mpr ⟨t,hx⟩,ht t x hx⟩
  have hc (t : Fin m) (X : Set α) (hx : X ⊆ W t) :
      (c '' X).ncard = (point M (F t.val) '' X).ncard := by
    have hh : c '' X = Prod.mk t '' (point M (F t.val) '' X) := by
      rw [image_image]
      exact image_congr fun x ha ↦ by simp [c,ht t x (hx ha)]
    rw [hh,ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  refine ⟨c,⟨h.monotone,h.zero,h.top,h.pos,h.step,?_,?_⟩,hp,hc⟩
  · intro t
    rw [hp]
    exact fun _ hx ↦ ⟨(hw t hx).1,fun h' ↦ (hw t hx).2
      (M.subset_closure _ (h.ground t.isLt.le) h')⟩
  intro t X hx hf
  have hs := hx.trans (hp t).subset
  rw [hc t X hs]
  exact hu t X hs hf

end Encoding

lemma Chain.uniform (h : Chain M F r) (hw : ∀ t, W t ⊆ activeLayer M F t)
    (hu : ∀ t : Fin m, r t ≤ 2 ∨ UniformOver M (F t.val) (W t) (r t)) (t : Fin m) :
    UniformOver M (F t.val) (W t) (r t) :=
  (hu t).elim (fun ht ↦ UniformOver.small (h.monotone (Nat.le_succ _))
    (h.ground t.isLt) (hw t) (h.step t) ht) id

variable [Fintype ι]

theorem Chain.general (h : Chain M F r) (hw : ∀ t, W t ⊆ activeLayer M F t)
    (hu : ∀ t : Fin m, r t ≤ 2 ∨ UniformOver M (F t.val) (W t) (r t))
    (hn : Fintype.card ι + 1 = dim M M.E) (hb : ∀ i, Adapted M F m (⋃ t, W t) (B i))
    (hc : ∀ t : Fin m, Narrow (r t) (point M (F t.val) '' (W t ∩ ⋃ i, B i)).ncard ∨
      (activeLayer M F t ⊆ W t ∧ (t.val+1 = m ∨ Modular M F t))) :
    ∃ A : ι → Fin (dim M M.E) → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin (dim M M.E) → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A j)) := by
  obtain ⟨c,g,hp,he⟩ := h.encode (h.nonempty (by omega)) hw (h.uniform hw hu)
  refine g.universal_prefix hn hb ?_
  intro t
  rcases hc t with hn'|⟨ha,hm⟩
  · left
    have hz : known B c Prod.fst t = c '' (W t ∩ ⋃ i, B i) := by
      rw [known,← image_part,← hp t]
      apply congrArg (c '' ·)
      ext x
      constructor
      · rintro ⟨hx,ht⟩
        exact ⟨⟨iUnion_subset (fun i ↦ (hb i).used) hx,ht⟩,hx⟩
      exact fun hx ↦ ⟨hx.2,hx.1.2⟩
    rw [hz,he t _ inter_subset_left]
    exact hn'
  right
  rw [hp]
  exact (hm.elim g.modular_top id).detect ha

end Rota.Delta.Layer
