import Arithmetic.Bases.Packing.RotaCorePiece

/-! Extending a partial placement one exceptional row at a time. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {p : α → β} {c b a : α → ι} {E W L : Set ι} {D X Y : Set α} {i j : ι}

def Clean (p : α → β) (c : α → ι) := ∀ i, InjOn p (fiber c i)

def Room (c b : α → ι) (E W : Set ι) (D Y : Set α) (i : ι) :=
  let J := W \ used D c b i
  let Z := part (Y \ D) c i
  J.ncard ≤ Z.ncard ∧ (J.ncard + E.ncard ≤ Z.ncard ∨ 2 * E.ncard ≤ J.ncard)

lemma Piece.choice (s : Piece p c E D b) (hp : Clean p c)
    (hr : Room c b E W D Y i) :
    ∃ f : (W \ used D c b i : Set ι) → α, Function.Injective f ∧
      ∀ j, f j ∈ part (Y \ D) c i ∧ p (f j) ∉ p '' part D b j := by
  let J := W \ used D c b i
  let Z := part (Y \ D) c i
  refine place_row J Z E.ncard (fun j x ↦ p x ∉ p '' part D b j) hr.1 hr.2 ?_ ?_
  · intro j _
    refine le_trans ?_ (s.size j)
    refine le_trans ?_ (Set.ncard_image_le (f := p))
    refine Set.ncard_le_ncard_of_injOn p (fun _ h ↦ not_not.mp h.2) ?_
    exact (hp i).mono fun _ h ↦ h.1.2
  · intro x _
    let H := part D p (p x)
    have hu : H.ncard ≤ E.ncard := by
      refine Set.ncard_le_ncard_of_injOn c (fun _ h ↦ s.inside h.1) ?_
      intro y hy z hz he
      exact hp (c z) he rfl (hy.2.trans hz.2.symm)
    refine le_trans ?_ (le_trans (Set.ncard_image_le (f := b)) hu)
    refine ncard_le_ncard ?_
    intro j hj
    obtain ⟨y,hy,hp⟩ := not_not.mp hj.2
    exact ⟨y,⟨hy.1,hp⟩,hy.2⟩

lemma Piece.add_row (s : Piece p c E D b) (hp : Clean p c)
    (hi : i ∈ E) (hr : Room c b E W D Y i) :
    ∃ X a, Piece p c E X a ∧ D ⊆ X ∧ EqOn a b D ∧
      (∀ x ∈ X \ D, c x = i ∧ x ∈ Y ∧ a x ∈ W) ∧ W ⊆ used X c a i := by
  obtain ⟨f,hf,hg⟩ := s.choice hp hr
  let g : α → ι := Function.extend f (fun j ↦ j.val) c
  have hgf (j) : g (f j) = j.val := hf.extend_apply _ _ _
  have hs : Piece p c E (Set.range f) g := by
    constructor
    · rintro _ ⟨j,rfl⟩
      exact (show c (f j) ∈ E from (hg j).1.2.symm ▸ hi)
    · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ he _
      exact congrArg f (Subtype.ext ((hgf j).symm.trans (he.trans (hgf k))))
  have hd : Disjoint D (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨j,rfl⟩
    exact (hg j).1.1.2 hx
  have good : ∀ x ∈ D, ∀ y ∈ Set.range f, b x = g y → c x ≠ c y ∧ p x ≠ p y := by
    rintro x hx _ ⟨j,rfl⟩ he
    have hb := he.trans (hgf j)
    exact ⟨fun hc ↦ j.property.2 ⟨x,⟨hx,hc.trans (hg j).1.2⟩,hb⟩,
      fun hy ↦ (hg j).2 ⟨x,⟨hx,hb⟩,hy⟩⟩
  obtain ⟨a,ha,hD,hX⟩ := s.merge hs hd good
  refine ⟨_,a,ha,subset_union_left,hD,?_,?_⟩
  · rintro _ ⟨hx,hn⟩
    obtain ⟨j,rfl⟩ := hx.resolve_left hn
    exact ⟨(hg j).1.2,(hg j).1.1.1,
      ((hX (mem_range_self j)).trans (hgf j)).symm ▸ j.property.1⟩
  · intro j hj
    by_cases h : j ∈ used D c b i
    · exact used_mono c i subset_union_left hD h
    let k : (W \ used D c b i : Set ι) := ⟨j,hj,h⟩
    exact ⟨f k,⟨.inr (mem_range_self k),(hg k).1.2⟩,(hX (mem_range_self k)).trans (hgf k)⟩

lemma Piece.fill (s : Piece p c E D b) (hp : Clean p c)
    (hr : ∀ i ∈ E, Room c b E W D Y i) (hh : L ⊆ E) :
    ∃ X a, Piece p c E X a ∧ D ⊆ X ∧ EqOn a b D ∧
      (∀ x ∈ X \ D, c x ∈ L ∧ x ∈ Y ∧ a x ∈ W) ∧ ∀ i ∈ L, W ⊆ used X c a i := by
  induction L, Set.toFinite L using Set.Finite.induction_on with
  | empty =>
    exact ⟨D,b,s,Set.Subset.rfl,Set.eqOn_refl _ _,fun _ h ↦ (h.2 h.1).elim,fun _ h ↦ h.elim⟩
  | @insert i L hi _ ih =>
    obtain ⟨X,a,hs,hd,he,hx,hf⟩ := ih ((Set.subset_insert i L).trans hh)
    have hu (x : α) (h : c x = i) (hx' : x ∈ X) : x ∈ D := by
      by_contra hn
      exact hi (h ▸ (hx x ⟨hx',hn⟩).1)
    have h₁ : used X c a i = used D c b i := by
      refine Set.Subset.antisymm ?_ (used_mono c i hd he)
      rintro _ ⟨x,hx',rfl⟩
      have h := hu x hx'.2 hx'.1
      exact ⟨x,⟨h,hx'.2⟩,(he h).symm⟩
    have h₂ : part (Y \ X) c i = part (Y \ D) c i := by
      ext x
      exact ⟨fun h ↦ ⟨⟨h.1.1,fun h' ↦ h.1.2 (hd h')⟩,h.2⟩,
        fun h ↦ ⟨⟨h.1.1,fun h' ↦ h.1.2 (hu x h.2 h')⟩,h.2⟩⟩
    have hi' := hh (mem_insert i L)
    have hr' : Room c a E W X Y i := by
      unfold Room
      rw [h₁,h₂]
      exact hr i hi'
    obtain ⟨Z,w,hs',hd',he',hx',hf'⟩ := hs.add_row hp hi' hr'
    refine ⟨Z,w,hs',hd.trans hd',fun _ h ↦ (he' (hd h)).trans (he h),?_,?_⟩
    · rintro x ⟨hz,hn⟩
      by_cases h : x ∈ X
      · obtain ⟨h₁,h₂,h₃⟩ := hx x ⟨h,hn⟩
        exact ⟨.inr h₁,h₂,(he' h).symm ▸ h₃⟩
      · obtain ⟨h₁,h₂,h₃⟩ := hx' x ⟨hz,h⟩
        exact ⟨.inl h₁,h₂,h₃⟩
    · rintro k (rfl|hk)
      · exact hf'
      · exact (hf k hk).trans (used_mono c k hd' he')

end Rota.Concentrated
