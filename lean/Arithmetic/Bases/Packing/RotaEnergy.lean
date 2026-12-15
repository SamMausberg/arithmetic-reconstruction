import Arithmetic.Bases.Packing.RotaEnergySearch

/-!
# A width constant below four

For a designated set of rank at most r in m input bases the sufficient
bound is 4r ≤ m + 3 + floor(r/200). A codegree minimization at each
induction step rules out the near-extremal rectangle of the search.
-/
noncomputable section
open scoped Classical
namespace Rota
open Matroid Finset Path Partial
namespace Energy
variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {M : Matroid α} {T : Set α} {c : α → ι} {f : α} {r : ℕ}

lemma gain (S : PartialPacking M c (T \ {f}))
    (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3 + r/200) : PartialPacking M c T := by
  obtain ⟨b,hb,hfree,hopt⟩ := spreadOut_exists S r
  have hnear := free_iff.mp hfree
  by_cases hdup : ∃ y, y ≠ f ∧ name b y = name b f ∧ tag T c y = tag T c f
  · obtain ⟨σ,d,h⟩ := search (Path.initial _ _ _ _) (credit_empty M T b f)
      hc hb hr hw hopt hdup
    have hbase (j : ι) : M.IsBase (fiber (b ∘ σ) j) := by
      have hj : M.IsBase (fiber (name b) (.inl j)) := by simpa using hb j
      have hu := improve_isBase_at (all_ground hb) h (.inl j) hj
      change M.IsBase (fiber (name (b ∘ σ)) (.inl j)) at hu
      simpa using hu
    refine ⟨b ∘ σ,hbase,?_⟩
    intro x hx y hy he hg
    have hc' : tag T c x = tag T c y :=
      (tag_left.mpr ⟨hx,hg⟩).trans (tag_left.mpr ⟨hy,rfl⟩).symm
    have he' : name b (σ x) = name b (σ y) := congrArg Sum.inl he
    by_cases ex : σ x = x <;> by_cases ey : σ y = y
    · have nx : x ≠ f := by rintro rfl; exact h.root ex
      have ny : y ≠ f := by rintro rfl; exact h.root ey
      exact hnear x ⟨hx,nx⟩ y ⟨hy,ny⟩ (by simpa [Function.comp_apply,ex,ey] using he) hg
    · rw [ex] at he'
      exact (h.absent y ey x (by rintro rfl; exact h.root ex) he' hc').elim
    · rw [ey] at he'
      exact (h.absent x ex y (by rintro rfl; exact h.root ey) he'.symm hc'.symm).elim
    exact h.distinct x y ex ey he' hc'
  refine ⟨b,hb,?_⟩
  intro x hx y hy he hg
  have hc' : tag T c x = tag T c y :=
    (tag_left.mpr ⟨hx,hg⟩).trans (tag_left.mpr ⟨hy,rfl⟩).symm
  by_cases ex : x = f
  · subst x
    by_contra hn
    exact hdup ⟨y,Ne.symm hn,congrArg Sum.inl he.symm,hc'.symm⟩
  by_cases ey : y = f
  · subst y
    exact (hdup ⟨x,ex,congrArg Sum.inl he,hc'⟩).elim
  exact hnear x ⟨hx,ex⟩ y ⟨hy,ey⟩ he hg


end Energy

theorem partial_energy_labelled {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (T : Set α) (r : ℕ) (hr : M.eRk T ≤ r)
    (hw : 4*r ≤ Fintype.card ι + 3 + r/200) : PartialPacking M c T := by
  classical
  refine Set.Finite.induction_on_subset (motive := fun U _ ↦ PartialPacking M c U)
    T (Set.toFinite _) ?_ ?_
  · exact ⟨c,hc,fun _ h ↦ h.elim⟩
  intro x S hx hs hxs ih
  apply Energy.gain (f := x) _ hc ((M.eRk_mono (Set.insert_subset hx hs)).trans hr) hw
  have he : insert x S \ {x} = S := by ext; simp; grind
  rwa [he]

/-- For a family of bases the designation can be made by physical point,
with arbitrary repetitions across input bases. -/
theorem partial_energy {β ι : Type*} [Fintype ι] (M : Matroid β)
    (B : ι → Set β) (hB : ∀ i, M.IsBase (B i)) (hfin : M.eRank ≠ ⊤)
    (T : Set β) (r : ℕ) (hr : M.eRk T ≤ r) (hw : 4*r ≤ Fintype.card ι + 3 + r/200) :
    ∃ b : Labels B → ι,
      (∀ j, Set.InjOn Sigma.fst (fiber b j ∩ point ⁻¹' T)) ∧
      (∀ j, Set.InjOn point (fiber b j)) ∧ (∀ j, M.IsBase (point '' fiber b j)) := by
  letI : ∀ i, Fintype (B i) := fun i ↦
    (Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans
      (ENat.coe_toNat hfin).symm)).fintype
  have hu : (M.comap (point (B := B))).eRk (point ⁻¹' T) ≤ r := by
    rw [M.eRk_comap]
    exact (M.eRk_mono (Set.image_preimage_subset _ _)).trans hr
  obtain ⟨b,hb,hc⟩ := partial_energy_labelled _ _ (lift_rows hB) _ r hu hw
  refine ⟨b,?_,fun j ↦ (Matroid.comap_isBase_iff.mp (hb j)).2.1,?_⟩
  · intro j x hx y hy hxy
    exact hc x hx.2 y hy.2 ((show b x = j from hx.1).trans (show b y = j from hy.1).symm) hxy
  · intro j
    apply (Matroid.comap_isBase_iff.mp (hb j)).1.isBase_of_isBase_subset (hB j)
    rw [← row_image B j]
    exact Set.image_mono (fun x _ ↦ (hB x.1).subset_ground x.2.2)

theorem width_energy_labelled {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (r : ℕ) (hr : M.eRank = r) (hw : 4*r ≤ Fintype.card ι + 3 + r/200) :
    RainbowPacking M c := by
  obtain ⟨b,hb,hu⟩ := partial_energy_labelled M c hc Set.univ r
    ((M.eRk_univ_eq).trans hr).le hw
  exact ⟨b,hb,fun x y ↦ hu x (Set.mem_univ _) y (Set.mem_univ _)⟩

theorem width_energy {β ι : Type*} [Fintype ι] (M : Matroid β)
    (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (r : ℕ) (hr : M.eRank = r) (hw : 4*r ≤ Fintype.card ι + 3 + r/200) :
    Rearrangement M B := by
  obtain ⟨b,hf,hp,hb⟩ := partial_energy M B hB (by rw [hr]; simp) Set.univ r
    ((M.eRk_univ_eq).trans hr).le hw
  exact ⟨b,fun j ↦ by simpa using hf j,hp,hb⟩

end Rota
