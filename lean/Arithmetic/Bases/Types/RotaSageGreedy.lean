import Arithmetic.Bases.Types.RotaRepeatRank

/-!
# Greedy rank marginals under one stable partition

When a set S is moved to the front of a list, every marginal belonging
to S increases weakly and every remaining marginal decreases weakly.
The total increase is at most the connectivity of S. We work directly
with rank increments, so this argument even applies to polymatroids.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense.Stable
open Binary

variable {α : Type*} [DecidableEq α] {S M E : Finset α} {l : List α}

def front (S : Finset α) (l : List α) : List α := l.filter (fun x ↦ decide (x ∈ S))
def back (S : Finset α) (l : List α) : List α := l.filter (fun x ↦ decide (x ∉ S))
def pass (S : Finset α) (l : List α) : List α := front S l ++ back S l

lemma front_set (S : Finset α) (l : List α) : (front S l).toFinset = l.toFinset ∩ S := by
  ext
  simp [front]

lemma back_set (S : Finset α) (l : List α) : (back S l).toFinset = l.toFinset \ S := by
  ext
  simp [back]

lemma pass_set (S : Finset α) (l : List α) : (pass S l).toFinset = l.toFinset := by
  rw [pass,List.toFinset_append,front_set,back_set]
  ext
  simp
  tauto

def gain (R : Rank α) (E : Finset α) (F : Finset α) (l : List α) : ℕ :=
  match l with
  | [] => 0
  | x :: xs => (if x ∈ E then R (insert x F) - R F else 0) + gain R E (insert x F) xs

variable (R : Rank α)

lemma gain_append (E F : Finset α) (l m : List α) : gain R E F (l ++ m) =
    gain R E F l + gain R E (F ∪ l.toFinset) m := by
  induction l generalizing F with
  | nil => simp [gain]
  | cons x l ih =>
    simp only [List.cons_append,gain,ih,List.toFinset_cons,union_insert,insert_union,add_assoc]

lemma gain_split (A B F : Finset α) (l : List α) :
    gain R A F l = gain R (A ∩ B) F l + gain R (A \ B) F l := by
  induction l generalizing F with
  | nil => simp [gain]
  | cons x l ih =>
    simp only [gain,mem_inter,mem_sdiff,ih]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha,hb] <;> omega

lemma gain_total (F : Finset α) (hl : l.toFinset ⊆ E) :
    gain R E F l + R F = R (F ∪ l.toFinset) := by
  induction l generalizing F with
  | nil => simp [gain]
  | cons x l ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hl
    have hh := ih (insert x F) hl.2
    have hm := R.mono (subset_insert x F)
    rw [gain,if_pos hl.1,List.toFinset_cons,union_insert,←insert_union,←hh]
    omega

lemma gain_zero (F : Finset α) (hl : Disjoint l.toFinset E) : gain R E F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [List.toFinset_cons,disjoint_insert_left] at hl
    rw [gain,if_neg hl.1,ih _ hl.2,add_zero]

private lemma step {F G : Finset α} (h : F ⊆ G) (x : α) :
    R (insert x G) - R G ≤ R (insert x F) - R F := by
  have h' := R.marginal h {x}
  simp only [union_singleton] at h'
  omega

lemma gain_front (hs : E ⊆ S) {F G : Finset α} (h : F ⊆ G) (l : List α) :
    gain R E G l ≤ gain R E F (front S l) := by
  induction l generalizing F G with
  | nil => simp [front,gain]
  | cons x l ih =>
    by_cases hx : x ∈ S
    · have he : front S (x :: l) = x :: front S l := by simp [front,hx]
      rw [he,gain,gain]
      exact Nat.add_le_add (by split; exact step R h x; exact Nat.le_refl 0)
        (ih (insert_subset_insert x h))
    · have he : front S (x :: l) = front S l := by simp [front,hx]
      rw [he,gain,if_neg (show x ∉ E from fun ha ↦ hx (hs ha)),zero_add]
      exact ih (h.trans (subset_insert x G))

lemma gain_back (hs : Disjoint E S) {F G : Finset α} (h : F ⊆ G)
    (hS : S ⊆ G) (l : List α) : gain R E G (back S l) ≤ gain R E F l := by
  induction l generalizing F G with
  | nil => simp [back,gain]
  | cons x l ih =>
    by_cases hx : x ∈ S
    · have he : back S (x :: l) = back S l := by simp [back,hx]
      rw [he,gain,if_neg (show x ∉ E from fun ha ↦ disjoint_left.mp hs ha hx),zero_add]
      exact ih (insert_subset (hS hx) h) hS
    · have he : back S (x :: l) = x :: back S l := by simp [back,hx]
      rw [he,gain,gain]
      exact Nat.add_le_add (by split; exact step R h x; exact Nat.le_refl 0)
        (ih (insert_subset_insert x h) (hS.trans (subset_insert x G)))

lemma gain_cap (E : Finset α) (l : List α) : gain R E ∅ l ≤ R E := by
  apply (gain_front R (S := E) Subset.rfl (F := ∅) Subset.rfl l).trans
  have hs : (front E l).toFinset ⊆ E := by rw [front_set]; exact inter_subset_right
  have h := gain_total R ∅ hs
  rw [Rank.val_empty,add_zero,empty_union] at h
  exact h.le.trans (R.mono hs)

private lemma disjoint_sdiff_left {A B : Finset α} : Disjoint (A \ B) B :=
  disjoint_left.mpr fun _ h hx ↦ (mem_sdiff.mp h).2 hx

lemma gain_pass_le (E : Finset α) (hl : l.toFinset = M) (hs : S ⊆ M) :
    gain R E ∅ (pass S l) ≤ gain R E ∅ l + (R S + R (M \ S) - R M) := by
  have hfront : (front S l).toFinset = S := by rw [front_set,hl,inter_eq_right.mpr hs]
  have h1 := gain_front R (E := S \ E) (S := S) sdiff_subset (F := ∅) (G := ∅) Subset.rfl l
  have h2 := gain_back R (E := E \ S) (S := S) disjoint_sdiff_left
    (F := ∅) (G := S) (empty_subset _) Subset.rfl l
  have h3 := gain_total R (E := S) (l := front S l) ∅ hfront.le
  rw [Rank.val_empty,add_zero,empty_union,hfront,gain_split R S E] at h3
  have h4 := gain_total R (E := M) (l := l) ∅ hl.le
  rw [Rank.val_empty,add_zero,empty_union,hl,gain_split R M S,inter_eq_right.mpr hs,
    gain_split R S E] at h4
  have h5 := gain_cap R (M \ S) l
  have h6 := gain_zero R (E := E \ S) (l := front S l) ∅ (by
    rw [hfront]; exact disjoint_sdiff_left.symm)
  have h7 := gain_zero R (E := E ∩ S) (l := back S l) S (by
    rw [back_set]; exact Disjoint.mono_right inter_subset_right disjoint_sdiff_left)
  rw [pass,gain_append,empty_union,hfront,gain_split R E S ∅ (front S l),
    gain_split R E S S (back S l),h6,h7,gain_split R E S ∅ l,inter_comm E S]
  omega

lemma gain_pass_ge (hE : E ⊆ M) (hl : l.toFinset = M) (hs : S ⊆ M) :
    gain R E ∅ l ≤ gain R E ∅ (pass S l) + (R S + R (M \ S) - R M) := by
  have h1 := gain_total R (E := M) (l := l) ∅ hl.le
  have h2 := gain_total R (E := M) (l := pass S l) ∅ (by rw [pass_set,hl])
  rw [pass_set] at h2
  rw [gain_split R M E,inter_eq_right.mpr hE] at h1 h2
  have h3 := gain_pass_le R (M \ E) hl hs
  omega

end Rota.Dense.Stable
