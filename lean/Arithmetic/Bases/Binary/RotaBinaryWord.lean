import Arithmetic.Bases.Binary.RotaBinaryPartition

/-!
# Binary words and the corresponding sets of side requests

All words are defined on a common index type. Only the finite domain `I`
matters, which lets us fix and delete one position without reindexing.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

abbrev Side (ι : Type*) := ι × Bool
abbrev Word (ι : Type*) := ι → Bool

variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {u v w : Word ι} {i j : ι} {b : Bool}

def opposite (w : Word ι) : Word ι := fun i ↦ !(w i)
def setBit (w : Word ι) (i : ι) (b : Bool) : Word ι := fun j ↦ if j = i then b else w j
def flip (w : Word ι) (i : ι) : Word ι := setBit w i (!(w i))

def pair (i : ι) : Finset (Side ι) := {(i, false), (i, true)}
def offered (I : Finset ι) : Finset (Side ι) := I ×ˢ univ
def sel (I : Finset ι) (w : Word ι) : Finset (Side ι) := I.image (fun i ↦ (i, w i))

/-- Number of matches to an arbitrary target. This includes ordinary Hamming
weight when the target is the constant true word. -/
def score (I : Finset ι) (u w : Word ι) : ℕ := (I.filter (fun i ↦ w i = u i)).card

omit [DecidableEq ι] in
@[simp] theorem opposite_apply (w : Word ι) (i : ι) : opposite w i = !(w i) := rfl

omit [DecidableEq ι] in
@[simp] theorem opposite_opposite (w : Word ι) : opposite (opposite w) = w := by
  funext i; simp

@[simp] theorem setBit_self (w : Word ι) (i : ι) (b : Bool) : setBit w i b i = b := by
  simp [setBit]

theorem setBit_other (w : Word ι) (b : Bool) (h : j ≠ i) : setBit w i b j = w j := by
  simp [setBit, h]

@[simp] theorem flip_self (w : Word ι) (i : ι) : flip w i i = !(w i) := by
  simp [flip]

theorem flip_other (w : Word ι) (h : j ≠ i) : flip w i j = w j :=
  setBit_other _ _ h

@[simp] theorem flip_flip (w : Word ι) (i : ι) : flip (flip w i) i = w := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [flip, setBit, h]

theorem flip_comm (w : Word ι) (i j : ι) : flip (flip w i) j = flip (flip w j) i := by
  by_cases hij : i = j
  · subst j; rfl
  funext k
  by_cases hi : k = i
  · subst k; simp [flip, setBit, hij]
  by_cases hj : k = j
  · subst k; simp [flip, setBit, hi]
  simp [flip, setBit, hi, hj]

@[simp] theorem mem_pair : (j, b) ∈ pair i ↔ j = i := by
  cases b <;> simp [pair]

theorem pair_eq (i : ι) (b : Bool) : pair i = {(i, b), (i, !b)} := by
  cases b
  · rfl
  · simp [pair, pair_comm]

omit [DecidableEq ι] in
@[simp] theorem mem_offered : (i, b) ∈ offered I ↔ i ∈ I := by simp [offered]

omit [DecidableEq ι] in
theorem offered_mono (h : I ⊆ J) : offered I ⊆ offered J := by
  rintro ⟨x, a⟩ hx
  exact mem_offered.mpr (h (mem_offered.mp hx))

omit [DecidableEq ι] in
@[simp] theorem card_offered (I : Finset ι) : (offered I).card = 2 * I.card := by
  simp [offered, Nat.mul_comm]

@[simp] theorem mem_sel : (i, b) ∈ sel I w ↔ i ∈ I ∧ w i = b := by
  simp [sel]

theorem sel_mono (w : Word ι) (h : I ⊆ J) : sel I w ⊆ sel J w := image_mono _ h

theorem sel_congr (h : ∀ i ∈ I, u i = v i) : sel I u = sel I v := by
  exact image_congr (fun i hi ↦ by rw [h i hi])

theorem sel_subset (I : Finset ι) (w : Word ι) : sel I w ⊆ offered I := by
  rintro ⟨x, a⟩ hx
  exact mem_offered.mpr (mem_sel.mp hx).1

@[simp] theorem sel_empty (w : Word ι) : sel ∅ w = ∅ := by simp [sel]

@[simp] theorem sel_insert (I : Finset ι) (w : Word ι) (i : ι) :
    sel (insert i I) w = insert (i, w i) (sel I w) := image_insert _ _ _

@[simp] theorem card_sel (I : Finset ι) (w : Word ι) : (sel I w).card = I.card :=
  card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)

theorem sel_union (I J : Finset ι) (w : Word ι) :
    sel (I ∪ J) w = sel I w ∪ sel J w := by
  ext ⟨x, a⟩
  simp only [mem_sel, mem_union]
  tauto

theorem sel_inter (I J : Finset ι) (w : Word ι) :
    sel (I ∩ J) w = sel I w ∩ sel J w := by
  ext ⟨x, a⟩
  simp only [mem_sel, mem_inter]
  tauto

theorem sel_opposite_union (I : Finset ι) (w : Word ι) :
    sel I w ∪ sel I (opposite w) = offered I := by
  ext ⟨i, b⟩
  simp only [mem_sel, mem_union, mem_offered, opposite_apply]
  cases b <;> cases w i <;> simp

theorem sel_subset_iff {A : Finset (Side ι)} :
    sel I w ⊆ A ↔ ∀ i ∈ I, (i, w i) ∈ A := image_subset_iff

theorem subset_sel_iff {A : Finset (Side ι)} :
    A ⊆ sel I w ↔ ∃ J ⊆ I, A = sel J w := by
  constructor
  · intro h
    refine ⟨A.image Prod.fst, ?_, ?_⟩
    · intro i hi
      obtain ⟨⟨x,b⟩, hx, rfl⟩ := mem_image.mp hi
      exact (mem_sel.mp (h hx)).1
    · ext ⟨x,b⟩
      rw [mem_sel]
      constructor
      · exact fun hx ↦ ⟨mem_image.mpr ⟨(x,b), hx, rfl⟩, (mem_sel.mp (h hx)).2⟩
      rintro ⟨hx, he⟩
      obtain ⟨⟨y,a⟩, hy, rfl⟩ := mem_image.mp hx
      have eq : a = b := (mem_sel.mp (h hy)).2.symm.trans he
      exact eq ▸ hy
  · rintro ⟨J, h, rfl⟩
    exact sel_mono _ h

theorem sel_erase (hi : i ∈ I) (w : Word ι) :
    sel I w = insert (i, w i) (sel (I.erase i) w) := by
  rw [← sel_insert, insert_erase hi]

theorem sel_setBit (hi : i ∈ I) (w : Word ι) (b : Bool) :
    sel I (setBit w i b) = insert (i,b) (sel (I.erase i) w) := by
  rw [sel_erase hi, setBit_self, sel_congr (I := I.erase i) (u := setBit w i b)
    (v := w) (fun _ hj ↦ setBit_other _ _ (mem_erase.mp hj).1)]

theorem sel_flip (hi : i ∈ I) (w : Word ι) :
    sel I (flip w i) = insert (i, !(w i)) (sel (I.erase i) w) := sel_setBit hi w _

omit [DecidableEq ι] in
theorem score_add_opposite (I : Finset ι) (u w : Word ι) :
    score I u w + score I (opposite u) w = I.card := by
  have he : I.filter (fun i ↦ w i = opposite u i) = I.filter (fun i ↦ ¬w i = u i) := by
    ext i
    simp only [mem_filter, opposite_apply]
    cases w i <;> cases u i <;> simp
  rw [score, score, he, filter_card_add_filter_neg_card_eq_card]

omit [DecidableEq ι] in
theorem score_comm (I : Finset ι) (u w : Word ι) : score I u w = score I w u := by
  simp [score, eq_comm]

omit [DecidableEq ι] in
theorem score_le (I : Finset ι) (u w : Word ι) : score I u w ≤ I.card := card_filter_le _ _

theorem score_erase (hi : i ∈ I) (u w : Word ι) :
    score I u w = score (I.erase i) u w + if w i = u i then 1 else 0 := by
  let f := fun k ↦ if w k = u k then (1 : ℕ) else 0
  simp only [score, card_filter]
  exact (sum_erase_add I f hi).symm

omit [DecidableEq ι] in
theorem score_congr (u : Word ι) (h : ∀ i ∈ I, w i = v i) :
    score I u w = score I u v := by
  unfold score
  exact congrArg Finset.card (filter_congr (fun i hi ↦ by rw [h i hi]))

theorem score_flip_up (hi : i ∈ I) (h : w i ≠ u i) :
    score I u (flip w i) = score I u w + 1 := by
  rw [score_erase hi, score_erase hi u w, flip_self, Bool.eq_not_of_ne h, Bool.not_not]
  have he := score_congr (I := I.erase i) (w := flip w i) (v := w) u
    (fun _ hj ↦ flip_other _ (mem_erase.mp hj).1)
  simp [he]

theorem score_flip_down (hi : i ∈ I) (h : w i = u i) :
    score I u w = score I u (flip w i) + 1 := by
  have hn : flip w i i ≠ u i := by simp [h]
  simpa using score_flip_up hi hn

end Rota.Binary
