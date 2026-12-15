import Arithmetic.Bases.Layers.DeltaLayerAlign

/-! Align full layers across a pair of columns for the alternating path argument. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α γ ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {j l k : Fin n} {i : ι} {D : Set ι} {u : α → γ} {s t : γ}
    {S T F G : Set α} {x y : α}

structure Track (u : α → γ) (t : γ) (A W : ι → Fin n → α) : Prop where
  layer : ∀ i j, u (W i j) = u (A i j)
  key : ∀ i j, u (A i j) = t → W i j = A i j

structure Match (u : α → γ) (t : γ) (A W : ι → Fin n → α) (j l : Fin n)
    : Prop extends Track u t A W where
  col : ∀ k, Injective (fun i ↦ W i k)
  same : ∀ i r, A i j = A r l → W i j = W r l
  rest : ∀ s ≠ t, slice u W s j = slice u W s l

variable {W : ι → Fin n → α}

lemma Match.symm (h : Match u t A W j l) : Match u t A W l j :=
  ⟨h.toTrack,h.col,fun _ _ he ↦ (h.same _ _ he.symm).symm,fun _ hn ↦ (h.rest _ hn).symm⟩

lemma Track.modify (h : Track u t A W) (D : Set ι) :
    Track u t (change A j l D) (change W j l D) := by
  constructor
  · intro i k
    unfold change
    split <;> exact h.layer _ _
  intro i k
  unfold change
  split <;> exact h.key _ _

lemma Track.slice_eq (h : Track u t A W) (j : Fin n) : slice u A t j = slice u W t j := by
  ext x
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨⟨i,h.key _ _ hi⟩,hi⟩
  rintro ⟨⟨i,rfl⟩,hi⟩
  exact ⟨⟨i,(h.key _ _ ((h.layer _ _).symm.trans hi)).symm⟩,hi⟩

lemma slice_card (ha : Injective (fun i ↦ A i j)) (u : α → γ) (s : γ) :
    (slice u A s j).ncard = {i | u (A i j) = s}.ncard := by
  refine (card (f:=fun i ↦ A i j) ?_).symm
  refine ⟨fun i hi ↦ ⟨column_mem _ _ _,hi⟩,ha.injOn,?_⟩
  rintro _ ⟨⟨i,rfl⟩,h⟩
  exact ⟨i,h,rfl⟩

lemma Track.slice_card_eq (h : Track u t A W)
    (ha : Injective (fun i ↦ A i j)) (hw : Injective (fun i ↦ W i j)) (s : γ) :
    (slice u A s j).ncard = (slice u W s j).ncard := by
  rw [slice_card ha,slice_card hw]
  simp only [h.layer]

lemma Match.transfer (h : Match u t A W j l)
    (hd : Disjoint (front W j l D) (column W l)) :
    Disjoint (front A j l D) (column A l) := by
  apply disjoint_left.mpr
  rintro x ⟨⟨i,hi,rfl⟩,hn⟩ ⟨r,hr⟩
  have he := h.same _ _ hr.symm
  refine disjoint_left.mp hd ⟨entry hi,?_⟩ ⟨r,he.symm⟩
  rintro ⟨p,hp,hq⟩
  exact hn ⟨r,(h.col l (hq.trans he)) ▸ hp,hr⟩

lemma Match.invariant (h : Match u t A W j l) (hd : Disjoint (front W j l D) (column W l))
    (hs : s ≠ t) : slice u (change W j l D) s j = slice u W s j := by
  unfold slice
  rw [change_column h.col]
  ext x
  constructor
  · rintro ⟨h'|h',hx⟩
    · exact ⟨h'.1,hx⟩
    exact (h.rest s hs).symm.subset ⟨slab_sub _ _ _ h',hx⟩
  rintro ⟨hx,hh⟩
  refine ⟨?_,hh⟩
  by_cases hu : x ∈ slab W l D
  · exact .inr hu
  exact .inl ⟨hx,fun hn ↦ disjoint_left.mp hd ⟨hn,hu⟩
    (part_sub ((h.rest s hs).subset ⟨hx,hh⟩))⟩

lemma matched [Fintype ι] (hA : Proper B A) (hne : j ≠ l)
    (hq : ∀ s, (slice u A s j).ncard = (slice u A s l).ncard) (t : γ) :
    ∃ W, Match u t A W j l := by
  obtain ⟨e,he⟩ := align (S:=column A l) (T:=column A j) (u:=u)
    (finite_range _) (finite_range _) (fun s ↦ (hq s).symm) t
  let W := fun i k ↦ if k = l then e (A i k) else A i k
  refine ⟨W,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i k
    by_cases hk : k = l
    · subst k
      exact (congrArg u (if_pos rfl)).trans (he.layer _ (column_mem _ _ _))
    simp [W,hk]
  · intro i k hi
    by_cases hk : k = l
    · subst k
      exact (if_pos rfl).trans (he.key _ (column_mem _ _ _) hi)
    simp [W,hk]
  · intro k i r h
    by_cases hk : k = l
    · subst k
      simp only [W,if_true] at h
      exact hA.col _ (he.inj (column_mem _ _ _) (column_mem _ _ _) h)
    exact hA.col k (by simpa [W,hk] using h)
  · intro i r h
    simp only [W,if_neg hne,if_true,h]
    exact (he.fixed _ (column_mem _ _ _) ⟨i,h⟩).symm
  intro s hs
  have h₁ : column W j = column A j := by simp [column,W,hne]
  have h₂ : slice u W s l = e '' part u (column A l) s := by
    ext x
    constructor
    · rintro ⟨⟨i,rfl⟩,hx⟩
      have hh : W i l = e (A i l) := if_pos rfl
      exact ⟨A i l,⟨column_mem _ _ _,(he.layer _ (column_mem _ _ _)).symm.trans
        ((congrArg u hh.symm).trans hx)⟩,hh.symm⟩
    rintro ⟨_,⟨⟨i,rfl⟩,hx⟩,rfl⟩
    exact ⟨⟨i,if_pos rfl⟩,(he.layer _ (column_mem _ _ _)).trans hx⟩
  rw [h₂,he.rest s hs,slice,h₁]

end Rota.Delta.Layer
