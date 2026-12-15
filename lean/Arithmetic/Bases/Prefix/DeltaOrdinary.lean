import Arithmetic.Bases.Prefix.DeltaAmbient

/-! Realize the prescribed complements of the length-three windows by
    cyclic shifts of the ordinary row. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α β : Type*} {n : ℕ} {B : Set α} {t : ZMod n → α}

/-- The n−3 ordinary rows. -/
def ordinary (t : ZMod n → α) (r : Fin (n-3)) (i : ZMod n) : α :=
  t (i + ((r.val + 3 : ℕ) : ZMod n))

lemma ordinary_bij (ht : BijOn t univ B) (r : Fin (n-3)) :
    BijOn (ordinary t r) univ B := by
  let e := Equiv.addRight ((r.val + 3 : ℕ) : ZMod n)
  have he : BijOn e univ univ := ⟨mapsTo_univ _ _,e.injective.injOn,fun i _ ↦
    ⟨e.symm i,mem_univ _,e.apply_symm_apply _⟩⟩
  exact ht.comp he

lemma ordinary_inj (ht : BijOn t univ B) (i : ZMod n) :
    Injective (fun r ↦ ordinary t r i) := by
  intro r s he
  have h := add_left_cancel (ht.injOn (mem_univ _) (mem_univ _) he)
  apply Fin.ext
  by_contra hne
  exact zmod_cast_ne (a := r.val+3) (b := s.val+3) (by omega) (by omega) (by omega) h

lemma ordinary_col [Finite α] (h₅ : 5 ≤ n) (ht : BijOn t univ B) (i : ZMod n) :
    range (fun r ↦ ordinary t r i) = B \ window t i := by
  have hc := ncard_diff_add_ncard_of_subset (window_subset ht i)
  rw [window_card h₅ ht,coord_card ht] at hc
  refine eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨r,rfl⟩
    refine ⟨(ordinary_bij ht _).mapsTo (mem_univ _),?_⟩
    have hne (m : ℕ) (hm : m < 3) : ordinary t r i ≠ t (i+m) :=
      fun he ↦ zmod_cast_ne (a := r.val+3) (b := m) (by omega) (by omega) (by omega)
        (add_left_cancel (ht.injOn (mem_univ _) (mem_univ _) he))
    have h₀ : ordinary t r i ≠ t i := by simpa using hne 0 (by decide)
    have h₁ : ordinary t r i ≠ t (i+1) := by simpa using hne 1 (by decide)
    have h₂ : ordinary t r i ≠ t (i+2) := by simpa using hne 2 (by decide)
    simp [window,h₀,h₁,h₂]
  · rw [ncard_range_of_injective (ordinary_inj ht i),Nat.card_fin]
    omega

/-- The column made up of the n−3 ordinary entries and the entry in
    the first exceptional row. -/
def prefixSet (P : Fin (n-3) → ZMod n → α) (z : ZMod n → α) (i : ZMod n) : Set α :=
  insert (z i) (range fun r ↦ P r i)

lemma prefix_finite (P : Fin (n-3) → ZMod n → α) (z : ZMod n → α) (i : ZMod n) :
    (prefixSet P z i).Finite := (finite_range _).insert _

lemma prefix_image [Finite α] (h₅ : 5 ≤ n) (ht : BijOn t univ B) (σ : α → β) (f : α → α)
    (i : ZMod n) :
    prefixSet (fun r ↦ σ ∘ ordinary t r) (σ ∘ f ∘ t) i = σ '' prefColumn B t f i := by
  rw [prefixSet,prefColumn,image_insert_eq,← ordinary_col h₅ ht,← range_comp]
  rfl

end Rota.Delta
