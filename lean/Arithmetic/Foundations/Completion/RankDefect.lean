import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rank growth of the successive images of a subspace, with a measured
failure of invariance. The cut has a steps to its left and b to its right. -/
namespace RankDefect
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def imageStep (X : V →ₗ[K] V) (B : Submodule K V) : ℕ → Submodule K V
  | 0 => B
  | n+1 => (imageStep X B n).map X

noncomputable def size (B : Submodule K V) : ℤ := finrank K B

theorem loss (X : V →ₗ[K] V) (B : Submodule K V) :
    size (B.map X) + size (B ⊓ LinearMap.ker X) = size B := by
  have eq := LinearMap.finrank_range_add_finrank_ker (X.domRestrict B)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq B, Submodule.map_comap_eq,
    Submodule.range_subtype] at eq
  unfold size
  exact_mod_cast eq

theorem gap (X : V →ₗ[K] V) {B C : Submodule K V} (h : B ≤ C) :
    size (C.map X) - size (B.map X) ≤ size C - size B := by
  have le : size (B ⊓ LinearMap.ker X) ≤ size (C ⊓ LinearMap.ker X) := by
    unfold size
    exact_mod_cast Submodule.finrank_mono (inf_le_inf_right _ h)
  linarith [loss X B, loss X C]

omit [FiniteDimensional K V] in
theorem steps_le (X : V →ₗ[K] V) {B C : Submodule K V} (h : B ≤ C) (n : ℕ) :
    imageStep X B n ≤ imageStep X C n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Submodule.map_mono ih

theorem gaps_decrease (X : V →ₗ[K] V) {B C : Submodule K V} (h : B ≤ C) :
    Antitone (fun i => size (imageStep X C i) - size (imageStep X B i)) := by
  apply antitone_nat_of_succ_le
  intro i
  exact gap X (steps_le X h i)

omit [FiniteDimensional K V] in
theorem shift (X : V →ₗ[K] V) (B : Submodule K V) (i : ℕ) :
    imageStep X (B.map X) i = imageStep X B (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (Submodule.map X) ih

theorem drops (X : V →ₗ[K] V) (B : Submodule K V) {i j : ℕ} (ij : i ≤ j) :
    size (imageStep X B j) - size (imageStep X B (j+1)) ≤
    size (imageStep X B i) - size (imageStep X B (i+1)) +
      (size (B ⊔ B.map X) - size B) := by
  let C := B ⊔ B.map X
  have h : B ≤ C := le_sup_left
  have g : B.map X ≤ C := le_sup_right
  have a := gaps_decrease X h (Nat.zero_le i)
  have b := gaps_decrease X g ij
  have c := Submodule.finrank_mono (steps_le X h j)
  change size (imageStep X C i) - size (imageStep X B i) ≤ size C - size B at a
  simp only [shift] at b
  have m : size (imageStep X B j) ≤ size (imageStep X C j) := by
    unfold size
    exact_mod_cast c
  change _ ≤ _ + (size C - size B)
  linarith

theorem rectangle (r : ℕ → ℤ) (d : ℤ)
    (h : ∀ i j, i ≤ j → r j - r (j+1) ≤ r i - r (i+1) + d) (a b : ℕ) :
    ((a:ℤ)+b) * r a ≤ (b:ℤ) * r 0 + (a:ℤ) * r (a+b) + (a:ℤ) * b * d := by
  have col (i : ℕ) (hi : i < a) (t : ℕ) :
      r a - r (a+t) ≤ (t:ℤ) * (r i - r (i+1) + d) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
      linarith [h i (a+t) (by omega)]
  have rows (t : ℕ) (ht : t ≤ a) :
      (t:ℤ) * (r a - r (a+b)) ≤ (b:ℤ) * (r 0 - r t + (t:ℤ)*d) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), col t ht b]
  linarith only [rows a le_rfl]

theorem rank_chord (X : V →ₗ[K] V) (B : Submodule K V) (a b : ℕ) :
    ((a:ℤ)+b) * size (imageStep X B a) ≤
      (b:ℤ) * size B + (a:ℤ) * size (imageStep X B (a+b)) +
      (a:ℤ)*b*(size (B ⊔ B.map X) - size B) :=
  rectangle (fun i => size (imageStep X B i)) _ (fun _ _ h => drops X B h) a b

/-- Total positive variation of the first n successive drops. -/
def rises (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => rises r i + max 0 ((r (i+1) - r (i+2)) - (r i - r (i+1)))

/-- Every rise spends a disjoint part of the original failure of invariance. -/
theorem variation (X : V →ₗ[K] V) (B : Submodule K V) (n : ℕ) :
    rises (fun i => size (imageStep X B i)) n ≤ size (B ⊔ B.map X) - size B := by
  let C := B ⊔ B.map X
  have h : B ≤ C := le_sup_left
  have g : B.map X ≤ C := le_sup_right
  have bound (t : ℕ) :
      rises (fun i => size (imageStep X B i)) t +
        (size (imageStep X C t) - size (imageStep X B t)) ≤ size C - size B := by
    induction t with
    | zero =>
      rw [rises, zero_add]
      exact le_rfl
    | succ t ih =>
      have a := gaps_decrease X h (Nat.le_succ t)
      have b := gaps_decrease X g (Nat.le_succ t)
      simp only [shift] at b
      rw [rises]
      apply add_le_of_le_sub_right
      apply add_le_of_le_sub_left
      apply max_le
      · linarith
      · linarith
  have dimle : size (imageStep X B n) ≤ size (imageStep X C n) := by
    unfold size
    exact_mod_cast Submodule.finrank_mono (steps_le X h n)
  change _ ≤ size C - size B
  linarith only [bound n, dimle]


/-- Sum of any selected drops to the right of each cut, plus the
terminal rank, is bounded by the ambient dimension. Selecting a maximum
on each finite suffix gives the dimension bound of Theorem 22.2. -/
theorem dimension (X : V →ₗ[K] V) (B : Submodule K V) (n : ℕ)
    (j : ℕ → ℕ) (hj : ∀ i, i ≤ j i) :
    size (imageStep X B n) +
      (∑ i ∈ Finset.range n,
        (size (imageStep X B (j i)) - size (imageStep X B (j i + 1)))) ≤
      size (⊤ : Submodule K V) := by
  let T : Submodule K V := ⊤
  have contain (i : ℕ) : imageStep X B (j i) ≤ imageStep X T i := by
    have nested : Antitone (imageStep X T) := by
      apply antitone_nat_of_succ_le
      intro m
      rw [← shift]
      exact steps_le X (show T.map X ≤ T from le_top) m
    exact (steps_le X (show B ≤ T from le_top) (j i)).trans (nested (hj i))
  have total (t : ℕ) :
      size (imageStep X T t) +
        (∑ i ∈ Finset.range t,
          (size (imageStep X B (j i)) - size (imageStep X B (j i + 1)))) ≤ size T := by
    induction t with
    | zero => simp [imageStep]
    | succ t ih =>
      simp only [Finset.sum_range_succ, imageStep] at ih ⊢
      linarith only [ih, gap X (contain t)]
  apply le_trans _ (total n)
  apply add_le_add_right
  unfold size
  exact_mod_cast Submodule.finrank_mono (steps_le X (show B ≤ T from le_top) n)


end RankDefect
