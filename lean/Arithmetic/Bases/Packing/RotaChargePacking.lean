import Arithmetic.Bases.Packing.RotaChargeSearch
import Arithmetic.Bases.Arrays.RotaRebalance

/-!
# Reserving rainbow entries in many rows

Delete one designation and rebalance the resulting partition. Any
failure for the remaining designation is a single duplicate, removable
by the search with the two rank potentials.
-/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}
open Finset
variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {c b : α → ι} {f : α} {R R' : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}
  {t v m : ℕ} {n : ι → ℕ} {j k : ι}


variable {q a : ℕ}

lemma gain (S : PartialPacking M c (T \ {f})) (hf : f ∈ T)
    (hc : ∀ i, M.IsBase (fiber c i)) (hrow : ∀ i, (cells T c i).ncard ≤ t)
    (ha : T.ncard ≤ a * Fintype.card ι) (hw : Range M T (Fintype.card ι) t (2*a+1) q) :
    PartialPacking M c T := by
  obtain ⟨b,hb,hnear,hcol⟩ := SparseRows.rebalance_average M c T f a ha S
  by_cases hdup : ∃ y, y ≠ f ∧ name b y = name b f ∧ tag T c y = tag T c f
  · obtain ⟨σ,d,h⟩ := complete (Path.initial _ _ _ _) (init _ _ _ _ _) hc hb hrow hcol hw hdup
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

omit [DecidableEq α] [DecidableEq ι] [Fintype ι] in
lemma Range.down (h : Range M T m t v q) {S : Set α} (hs : S ⊆ T) :
    Range M S m t v q := by
  refine ⟨?_,h.enough⟩
  have h₁ := Set.ncard_le_ncard hs
  have h₂ := rk_mono M hs
  have h₃ := h.total
  omega

omit [DecidableEq α] [DecidableEq ι] in
theorem pack (hc : ∀ i, M.IsBase (fiber c i)) (hrow : ∀ i, (cells T c i).ncard ≤ t)
    (ha : T.ncard ≤ a * Fintype.card ι) (hw : Range M T (Fintype.card ι) t (2*a+1) q) :
    PartialPacking M c T := by
  classical
  refine Set.Finite.induction_on_subset (motive := fun U _ => PartialPacking M c U)
    T (Set.toFinite _) ?_ ?_
  · exact ⟨c,hc,fun _ h => h.elim⟩
  intro x S hx hs hxs ih
  have ht := Set.insert_subset hx hs
  apply gain (f := x) (T := insert x S) _ (Set.mem_insert _ _) hc _ _ (hw.down ht)
  · have he : insert x S \ {x} = S := by ext; simp; grind
    rwa [he]
  · intro i
    exact (Set.ncard_le_ncard (s := cells (insert x S) c i) (t := cells T c i)
      (fun _ h => ⟨ht h.1,h.2⟩)).trans (hrow i)
  exact (Set.ncard_le_ncard ht).trans ha

end Rota.Charge
