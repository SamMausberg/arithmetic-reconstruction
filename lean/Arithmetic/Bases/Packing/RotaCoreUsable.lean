import Arithmetic.Bases.Packing.RotaCoreBudget

/-! Existence of a usable step or terminal opportunity. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular Path Partial

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {M : Matroid α} {c b : α → ι} {n d t u : ℕ} {F T W : Set α} {E I : Set ι}
    {x f : α} {R : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}

omit [Fintype α] [Fintype ι] in
lemma ordinary {e : α → ℕ} (hf : f ∉ F)
    (S : Search (tag W c) (name b) f (jump M F b f) R e P U) :
    (R : Set α) ⊆ Fᶜ := by
  intro y hy
  by_cases he : y = f
  · exact he ▸ hf
  obtain ⟨σ,_,w,_⟩ := S.reach y hy
  obtain ⟨z,hz⟩ := σ.surjective y
  have hne : σ z ≠ z := by
    intro h
    have h' : y = z := hz.symm.trans h
    exact he (hz.symm.trans (h'.symm ▸ w.last))
  have hs := (w.step z ⟨hne,fun h ↦ he (hz.symm.trans h)⟩).2
  rwa [hz] at hs

omit [DecidableEq α] [DecidableEq ι] in
lemma count_names (A : Set ι) (L : Finset (ι ⊕ α)) (g : α → ι) (B : Set α)
    (h : ∀ i ∈ A, Sum.inl i ∈ L ∨ ∃ x ∈ B, g x = i) :
    A.ncard ≤ L.card + B.ncard := by
  have hs : (Sum.inl : ι → ι ⊕ α) '' A ⊆ (L : Set (ι ⊕ α)) ∪ (Sum.inl ∘ g) '' B := by
    rintro _ ⟨i,hi,rfl⟩
    rcases h i hi with hl|⟨x,hx,he⟩
    · exact .inl hl
    · exact .inr ⟨x,hx,congrArg Sum.inl he⟩
  have hh := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,Set.ncard_coe_finset] at hh
  exact hh.trans (Nat.add_le_add_left Set.ncard_image_le _)

omit [Fintype ι] in
lemma pay_row (L : Ledger (tag W c) (name b) f R P U) (hw : W ⊆ T)
    (ht : ∀ i, (part T c i).ncard ≤ t) (i : ι) : (P (.inl i)).card ≤ t := by
  have hh : (row (tag W c) R (.inl i) : Set α) ⊆ part T c i := by
    intro x hx
    obtain ⟨hx,he⟩ := tag_left.mp (Finset.mem_filter.mp hx).2
    exact ⟨hw hx,he⟩
  have hu := (ncard_le_ncard hh).trans (ht i)
  rw [Set.ncard_coe_finset] at hu
  exact (L.rows _).trans ((Nat.sub_le _ _).trans hu)

omit [DecidableEq α] [DecidableEq ι] in
lemma pay_col (h : Input M c n) (hb : ∀ j, M.IsBase (fiber b j))
    (hu : ∀ j, (part T b j).ncard ≤ u) (C : Funded n d T F b f R U)
    (j : ι) : (paid (U (.inl j))).card ≤ u + d + 1 := by
  have hs := wall_sub F R b f j
  have ht : wall F R b f j ∩ T ⊆ part T b j := fun _ hx ↦ ⟨hx.2,hs hx.1⟩
  have hv := (ncard_le_ncard hs).trans_eq (base_size h.rank (hb j))
  have hx := (ncard_le_ncard ht).trans (hu j)
  have := C j
  unfold coins at this
  omega

lemma usable (h : Input M c n) (p : Prefix M c b E I n)
    (hb : ∀ j, M.IsBase (fiber b j)) (hw : W ⊆ T)
    (hf : f ∈ R) (hr : (R : Set α) ⊆ (cohort c E)ᶜ)
    (ht : ∀ i, (part T c i).ncard ≤ t) (hu : ∀ j, (part T b j).ncard ≤ u)
    (hpos : 0 < t) (hk : 2*t+(2*u+d+1) ≤ (E ∪ I)ᶜ.ncard)
    (L : Ledger (tag W c) (name b) f R P U)
    (C : Funded n d T (cohort c E) b f R U) :
    ∃ (x : α) (j : ι), x ∈ R ∧ x ∉ M.closure (wall (cohort c E) R b f j) ∧
      Absent (tag W c) (name b) f (tag W c x) (.inl j) ∧
      Sum.inl j ∉ P (tag W c x) := by
  by_contra hstall
  have blocked (i j : ι)
      (hij : ¬ part (R : Set α) c i ⊆ M.closure (wall (cohort c E) R b f j)) :
      Sum.inl j ∈ P (.inl i) ∨ ∃ y ∈ T, b y = j ∧ c y = i := by
    obtain ⟨x,⟨hx,hxi⟩,hout⟩ := Set.not_subset.mp hij
    have ht' : x ∈ W := by
      by_contra hxt
      have hx' : x ∉ M.closure (col b f R j : Set α) := by
        intro hx'
        apply hout
        apply M.closure_mono _ hx'
        intro z hz
        obtain ⟨hz,hne,hb⟩ := Finset.mem_filter.mp hz
        exact .inr ⟨⟨hz,hne⟩,hb⟩
      exact hstall ⟨x,j,hx,hout,private_free L hb hx hxt hx'⟩
    by_cases hp : Sum.inl j ∈ P (.inl i)
    · exact .inl hp
    right
    by_contra hn
    apply hstall
    refine ⟨x,j,hx,hout,?_⟩
    rw [tag_left.mpr ⟨ht',hxi⟩]
    refine ⟨?_,hp⟩
    intro y _ hy he
    exact hn ⟨y,hw (tag_left.mp he).1,name_eq.mp hy,(tag_left.mp he).2⟩
  refine pressure h p hb hf hr (2*t) (2*u+d+1) (by omega) hk ?_ ?_
  · intro i
    refine le_trans (count_names _ (P (.inl i)) b (part T c i) ?_) ?_
    · intro j hij
      rcases blocked i j hij with hp|⟨y,hy,hj,hi⟩
      · exact .inl hp
      · exact .inr ⟨y,⟨hy,hi⟩,hj⟩
    · have := pay_row L hw ht i
      have := ht i
      omega
  · intro j
    refine le_trans (count_names _ (paid (U (.inl j))) c (part T b j) ?_) ?_
    · intro i hij
      rcases blocked i j hij with hp|⟨y,hy,hj,hi⟩
      · exact .inl (mem_paid.mpr (L.paid _ _ hp))
      · exact .inr ⟨y,⟨hy,hj⟩,hi⟩
    · have := pay_col h hb hu C j
      have := hu j
      omega

end Rota.Concentrated
