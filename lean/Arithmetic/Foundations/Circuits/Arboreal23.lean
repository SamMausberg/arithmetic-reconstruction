import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# A square-summable cocycle on a rooted incidence tree

A level is finite. Number its faces and the cells just below it. Each such cell
has one parent and exactly d children, and each face of the next level is a
child exactly once. Arbitrary real incidence signs are allowed.

The conclusion includes the actual signed equations at every cell and the
summability of the squared cochain with the prescribed face weights. The
passage from an abstract simplicial complex to numbered levels, the critical
spectral statement, and the non-tree examples are in the paper.
-/

namespace Arboreal23

noncomputable section

/-- The tree is specified by its levels, with no regularity assumption.
The bound on the number of cells beyond a non-root level follows by
counting at most D−1 forward incidences per face. -/
structure Layers (d D : ℕ) where
  faces : ℕ → ℕ
  cells : ℕ → ℕ
  singleRoot : faces 0 = 1
  rootIncident : 0 < cells 0
  parent : ∀ n, Fin (cells n) → Fin (faces n)
  child : ∀ n, (Fin (cells n) × Fin d) ≃ Fin (faces (n+1))
  weight : ∀ n, Fin (faces n) → ℕ
  atRoot : ∀ x, weight 0 x = cells 0
  positive : ∀ n x, 0 < weight n x
  bounded : ∀ n x, weight n x ≤ D
  forward : ∀ n, cells (n+1) ≤ faces (n+1) * (D-1)
  parentSign : ∀ n, Fin (cells n) → ℝ
  childSign : ∀ n, Fin (cells n) → Fin d → ℝ
  parentUnit : ∀ n j, (parentSign n j)^2 = 1
  childUnit : ∀ n j i, (childSign n j i)^2 = 1

namespace Layers

variable {d D : ℕ} (X : Layers d D)

abbrev Cochain := (n : ℕ) → Fin (X.faces n) → ℝ

/-- Signed sum around a top simplex. -/
def coboundary (f : X.Cochain) (n : ℕ) (j : Fin (X.cells n)) : ℝ :=
  X.parentSign n j * f n (X.parent n j) +
    ∑ i : Fin d, X.childSign n j i * f (n+1) (X.child n (j,i))

def energy (f : X.Cochain) (n : ℕ) : ℝ :=
  ∑ i, (X.weight n i : ℝ) * (f n i)^2

/-- At a child we can recover its unique cell and child index. -/
def branchFlow : X.Cochain
  | 0 => fun _ => 1
  | n+1 => fun x =>
    let ji := (X.child n).symm x;
    -(X.childSign n ji.1 ji.2 * X.parentSign n ji.1) *
      branchFlow n (X.parent n ji.1) / d

theorem split_child (n : ℕ) (j : Fin (X.cells n)) (i : Fin d) :
    X.branchFlow (n+1) (X.child n (j,i)) =
    -(X.childSign n j i * X.parentSign n j) * X.branchFlow n (X.parent n j) / d := by
  simp [branchFlow]

theorem signed_equation (hd : 0 < d) (n : ℕ) (j : Fin (X.cells n)) :
    X.coboundary X.branchFlow n j = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have term (i : Fin d) :
      X.childSign n j i * X.branchFlow (n+1) (X.child n (j,i)) =
        -(X.parentSign n j * X.branchFlow n (X.parent n j)) / d := by
    rw [X.split_child]
    linear_combination (-(X.parentSign n j * X.branchFlow n (X.parent n j)) / d) *
      X.childUnit n j i
  unfold coboundary
  simp_rw [term]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem split_square (n : ℕ) (i : Fin (X.faces n)) :
    (X.branchFlow n i)^2 = ((1 : ℝ) / d^2)^n := by
  induction n with
  | zero => simp [branchFlow]
  | succ n ih =>
    obtain ⟨⟨j,k⟩, rfl⟩ := (X.child n).surjective i
    rw [X.split_child, div_pow, mul_pow, neg_sq, mul_pow, X.childUnit, X.parentUnit,
      ih, pow_succ]
    ring

theorem next_size (n : ℕ) : X.faces (n+1) = X.cells n * d := by
  simpa using (Fintype.card_congr (X.child n)).symm

def mass (n : ℕ) : ℝ := (X.faces n : ℝ) * ((1 : ℝ) / d^2)^n

theorem first_mass (hd : 0 < d) : X.mass 1 = (X.cells 0 : ℝ) / d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [mass, X.next_size 0]
  push_cast
  field_simp

theorem mass_step (hd : 0 < d) (n : ℕ) :
    X.mass (n+2) ≤ X.mass (n+1) * ((↑(D-1) : ℝ) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h : (X.cells (n+1) : ℝ) ≤ (X.faces (n+1) : ℝ) * (↑(D-1) : ℝ) := by
    exact_mod_cast X.forward n
  unfold mass
  rw [X.next_size (n+1), Nat.cast_mul, pow_succ _ (n+1)]
  calc
    _ ≤ (X.faces (n+1) * (↑(D-1) : ℝ) * d) *
        (((1 : ℝ) / d^2)^(n+1) * (1 / d^2)) := by
          gcongr
    _ = _ := by field_simp

theorem mass_bound (hd : 0 < d) (n : ℕ) :
    X.mass (n+1) ≤ ((X.cells 0 : ℝ) / d) * ((↑(D-1) : ℝ) / d)^n := by
  induction n with
  | zero => simp [X.first_mass hd]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact (X.mass_step hd n).trans (mul_le_mul_of_nonneg_right ih (by positivity))

theorem root_energy : X.energy X.branchFlow 0 = X.cells 0 := by
  simp [energy, branchFlow, X.atRoot, X.singleRoot]

theorem layer_bound (n : ℕ) : X.energy X.branchFlow n ≤ (D : ℝ) * X.mass n := by
  calc
    _ ≤ ∑ _ : Fin (X.faces n), (D : ℝ) * ((1 : ℝ)/d^2)^n := by
      apply Finset.sum_le_sum
      intro i _
      rw [X.split_square]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast X.bounded n i) (by positivity)
    _ = _ := by simp [mass]; ring

theorem energy_bound (hD : 0 < D) (hd : D ≤ d) :
    Summable (X.energy X.branchFlow) ∧
    ∑' n, X.energy X.branchFlow n ≤ (X.cells 0 : ℝ) * (d+1) / (d+1-(D:ℝ)) := by
  have hpos : 0 < d := lt_of_lt_of_le hD hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hpos
  have hsmall : (↑(D-1) : ℝ) / d < 1 := by
    rw [div_lt_one hd']
    exact_mod_cast (show D-1 < d by omega)
  have hgeo := summable_geometric_of_lt_one (by positivity) hsmall
  have major := hgeo.mul_left ((D : ℝ) * ((X.cells 0 : ℝ) / d))
  have bound (n : ℕ) : X.energy X.branchFlow (n+1) ≤ (D : ℝ) * ((X.cells 0 : ℝ) / d) *
      ((↑(D-1) : ℝ)/d)^n := by
    rw [mul_assoc]
    exact (X.layer_bound _).trans (mul_le_mul_of_nonneg_left (X.mass_bound hpos n)
      (by positivity))
  have tail := Summable.of_nonneg_of_le (fun n => by unfold energy; positivity) bound major
  have full : Summable (X.energy X.branchFlow) := (summable_nat_add_iff 1).mp tail
  refine ⟨full, ?_⟩
  rw [full.tsum_eq_zero_add, X.root_energy]
  have tsum := tail.tsum_le_tsum bound major
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hsmall] at tsum
  apply (add_le_add (le_refl _) tsum).trans
  rw [Nat.cast_sub hD, Nat.cast_one]
  have hdD : (D : ℝ) ≤ d := by exact_mod_cast hd
  have dpos : (0:ℝ) < (d:ℝ) + 1 - D := by linarith
  have iden : (1 : ℝ) - ((D:ℝ)-1)/d = ((d:ℝ)+1-D)/d := by field_simp; ring
  rw [iden]
  apply le_of_eq
  field_simp
  ring

/-- Conjecture 4.4 in the rooted, numbered incidence model. -/
theorem square_summable_cocycle (hD : 0 < D) (hd : D ≤ d) :
    ∃ f : X.Cochain, (∃ root, f 0 root = 1) ∧
      (∀ n j, X.coboundary f n j = 0) ∧ Summable (X.energy f) ∧
      ∑' n, X.energy f n ≤ (X.cells 0 : ℝ) * (d+1) / (d+1-(D:ℝ)) := by
  exact ⟨X.branchFlow, ⟨⟨0, by rw [X.singleRoot]; decide⟩, by simp [branchFlow]⟩,
    X.signed_equation (hD.trans_le hd), X.energy_bound hD hd⟩

end Layers

end

end Arboreal23
