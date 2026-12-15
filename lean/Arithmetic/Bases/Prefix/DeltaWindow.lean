import Arithmetic.Bases.Prefix.DeltaLoad
import Arithmetic.Bases.Prefix.DeltaCycle

/-! Consecutive windows of length three satisfy the required spreading
    bound, since taking predecessors twice grows any set by two unless
    the full cycle is reached sooner. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {n : ℕ} [NeZero n] {B : Set α}
  {t : ZMod n → α} {A : Set (ZMod n)}

def around (A : Set (ZMod n)) := {i | i ∈ A ∨ i+1 ∈ A}

lemma around_inc (ha : A.Nonempty) :
    min n (A.ncard+1) ≤ (around A).ncard := by
  by_cases he : A = univ
  · rw [he,show around (univ : Set (ZMod n)) = univ by ext; simp [around],
      ncard_univ,Nat.card_zmod]
    exact min_le_left _ _
  obtain ⟨a,ha⟩ := ha
  have hn : ¬ ∀ i, a - i ∈ A := by
    intro hh
    apply he
    exact eq_univ_of_forall (fun j ↦ by simpa using hh (a-j))
  obtain ⟨i,hi,hi'⟩ := boundary (fun i ↦ a - i ∈ A) (by simpa) hn
  have hsub : A ⊂ around A := by
    refine ⟨fun _ h ↦ Or.inl h,fun hh ↦ hi' (hh ?_)⟩
    exact Or.inr (by rw [← sub_sub,sub_add_cancel]; exact hi)
  exact (min_le_right _ _).trans (ncard_lt_ncard hsub)

omit [NeZero n] in
section

/-- The three coordinates omitted by the ordinary rows at start i. -/
def window (t : ZMod n → α) (i : ZMod n) : Set α := {t i,t (i+1),t (i+2)}

lemma window_subset (ht : BijOn t univ B) (i : ZMod n) : window t i ⊆ B :=
  insert_subset_iff.mpr ⟨ht.mapsTo (mem_univ _),pair_subset_iff.mpr
    ⟨ht.mapsTo (mem_univ _),ht.mapsTo (mem_univ _)⟩⟩

lemma zmod_cast_ne {a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro hh
  have him := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at him
  exact hne him

lemma window_ne (hn : 5 ≤ n) (ht : BijOn t univ B) (i : ZMod n) :
    t i ≠ t (i+1) ∧ t i ≠ t (i+2) ∧ t (i+1) ≠ t (i+2) := by
  have hne (a b : ℕ) (ha : a < n) (hb : b < n) (he : a ≠ b) :
      t (i+(a : ZMod n)) ≠ t (i+(b : ZMod n)) :=
    fun h ↦ zmod_cast_ne ha hb he (add_left_cancel (ht.injOn (mem_univ _) (mem_univ _) h))
  exact ⟨by simpa using hne 0 1 (by omega) (by omega) (by omega),
    by simpa using hne 0 2 (by omega) (by omega) (by omega),
    by simpa using hne 1 2 (by omega) (by omega) (by omega)⟩

lemma window_card (hn : 5 ≤ n) (ht : BijOn t univ B) (i : ZMod n) :
    (window t i).ncard = 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := window_ne hn ht i
  rw [window,ncard_insert_of_notMem (by simp [h₁,h₂]),ncard_pair h₃]

end

lemma window_spread (ht : BijOn t univ B) : Spread (window t) B n := by
  intro C hc hne
  have hr : range t = B := by simpa using ht.image_eq
  let A := t ⁻¹' C
  have hi := ht.injOn.mono (subset_univ A)
  have he : t '' A = C := image_preimage_eq_of_subset (hc.trans hr.symm.subset)
  have hca : A.ncard = C.ncard := by rw [← ncard_image_of_injOn hi,he]
  have ha : A.Nonempty := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨i,hi,_⟩ := he.symm.subset ha
    exact ⟨i,hi⟩
  have h₁ := around_inc ha
  have h₂ := around_inc (show (around A).Nonempty from
    ha.mono (fun _ h ↦ Or.inl h))
  have hsub : around (around A) ⊆ {i | (window t i ∩ C).Nonempty} := by
    rintro i ((h | h) | (h | h))
    · exact ⟨t i,by simp [window],h⟩
    · exact ⟨t (i+1),by simp [window],h⟩
    · exact ⟨t (i+1),by simp [window],h⟩
    · rw [add_assoc,one_add_one_eq_two] at h
      exact ⟨t (i+2),by simp [window],h⟩
  exact le_trans (by omega) (ncard_le_ncard hsub)

end Rota.Delta
