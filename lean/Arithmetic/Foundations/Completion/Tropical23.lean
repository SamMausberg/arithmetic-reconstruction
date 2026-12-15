import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.End
import Mathlib.Tactic

/-!
# Tropical rank and the rigidity of every lift

A cover by positions of minimum weight produces a second permutation.
For the opposite direction of changes an untouched diagonal of the
squared-distance array still gives a strict minimum. The last lemma
isolates the valuation of the chosen monomial on a sphere of exponents.
-/
namespace Tropical23
open Equiv Finset
variable {ι : Type*} [Fintype ι]

/-- If all large rectangles contain arcs, the graph has a nonempty set
in which every vertex can take a step to another vertex of the set. -/
lemma closed_part (R : ι → ι → Prop) {k : ℕ} (size : 2*k ≤ Fintype.card ι)
    (hit : ∀ A B : Finset ι, k ≤ A.card → k ≤ B.card →
      ∃ i ∈ A, ∃ j ∈ B, R i j) :
    ∃ S : Finset ι, S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ R i j := by
  classical
  by_contra! no
  have build : ∀ l ≤ k, ∃ T : Finset ι, T.card = l ∧
      ∀ i ∈ T, ∀ j ∉ T, ¬ R i j := by
    intro l hl
    induction l with
    | zero => exact ⟨∅, by simp⟩
    | succ l ih =>
      obtain ⟨T, card, out⟩ := ih (by omega)
      have pos : 0 < (univ \ T).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card]
        omega
      obtain ⟨x, hx, sink⟩ := no _ (card_pos.mp pos)
      have hx' := (mem_sdiff.mp hx).2
      refine ⟨insert x T, by rw [card_insert_of_notMem hx', card], ?_⟩
      intro i hi j hj
      have jT : j ∉ T := fun h => hj (mem_insert_of_mem h)
      have jx : x ≠ j := by rintro rfl; exact hj (mem_insert_self ..)
      rcases mem_insert.mp hi with rfl | hi
      · exact sink _ (mem_sdiff.mpr ⟨mem_univ _, jT⟩) jx
      · exact out _ hi _ jT
  obtain ⟨T, card, out⟩ := build k le_rfl
  have large : k ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card]
    omega
  obtain ⟨i, hi, j, hj, arc⟩ := hit T _ card.ge large
  exact out i hi j (mem_sdiff.mp hj).2 arc

/-- Pass to a smallest nonempty set admitting successors. Any choice
of successors maps this set onto itself, hence permutes it. -/
lemma move (R : ι → ι → Prop)
    (exists_step : ∃ S : Finset ι, S.Nonempty ∧
      ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ R i j) :
    ∃ τ : Perm ι, (∃ i, τ i ≠ i) ∧ ∀ i, τ i = i ∨ R i (τ i) := by
  classical
  let good := fun S : Finset ι => S.Nonempty ∧
    ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ R i j
  let pool := univ.filter good
  have nonempty : pool.Nonempty := by
    obtain ⟨S, hs⟩ := exists_step
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨S, hs, least⟩ := exists_min_image pool card nonempty
  have g : good S := (mem_filter.mp hs).2
  choose f hf ne rel using g.2
  let p : S → S := fun x => ⟨f x x.property, hf x x.property⟩
  let T : Finset ι := univ.image (fun x : S => (p x : ι))
  have sub : T ⊆ S := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (p x).property
  have Tgood : good T := by
    constructor
    · obtain ⟨i, hi⟩ := g.1
      exact ⟨_, mem_image.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩⟩
    · intro i hi
      exact ⟨_, mem_image.mpr ⟨⟨i, sub hi⟩, mem_univ _, rfl⟩, ne i _, rel i _⟩
  have eq := eq_of_subset_of_card_le sub (least T (mem_filter.mpr ⟨mem_univ _, Tgood⟩))
  have onto : Function.Surjective p := by
    intro y
    have hy : y.val ∈ T := eq.symm ▸ y.property
    obtain ⟨x, _, heq⟩ := mem_image.mp hy
    exact ⟨x, Subtype.ext heq⟩
  let e := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  refine ⟨Perm.ofSubtype e, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := g.1
    refine ⟨i, ?_⟩
    rw [Perm.ofSubtype_apply_of_mem e hi]
    exact (ne i hi).symm
  · intro i
    by_cases hi : i ∈ S
    · right
      rw [Perm.ofSubtype_apply_of_mem e hi]
      exact rel i hi
    · exact Or.inl (Perm.ofSubtype_apply_of_not_mem e hi)

/-- The cycle argument of (1.1), with no hypothesis of optimality.
The second permutation is no more expensive in any individual row. -/
theorem alternative {k : ℕ} (size : 2*k ≤ Fintype.card ι)
    (G : ι → ι → Prop)
    (hit : ∀ A B : Finset ι, k ≤ A.card → k ≤ B.card →
      ∃ i ∈ A, ∃ j ∈ B, G i j)
    (W : ι → ι → ℝ) (cheap : ∀ i j, G i j → ∀ t, W i j ≤ W i t)
    (π : Perm ι) :
    ∃ σ : Perm ι, σ ≠ π ∧ ∀ i, W i (σ i) ≤ W i (π i) := by
  classical
  let R := fun i j => G i (π j)
  have hit' : ∀ A B : Finset ι, k ≤ A.card → k ≤ B.card →
      ∃ i ∈ A, ∃ j ∈ B, R i j := by
    intro A B ha hb
    obtain ⟨i, hi, y, hy, h⟩ :=
      hit A (B.image π) ha (by rwa [card_image_of_injective _ π.injective])
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact ⟨i, hi, j, hj, h⟩
  obtain ⟨τ, ⟨i, moved⟩, arcs⟩ := move R (closed_part R size hit')
  refine ⟨τ.trans π, ?_, ?_⟩
  · intro h
    exact moved (π.injective (congrArg (fun σ : Perm ι => σ i) h))
  · intro j
    change W j (π (τ j)) ≤ W j (π j)
    rcases arcs j with e | a
    · rw [e]
    · exact cheap _ _ a _

theorem tied {k : ℕ} (size : 2*k ≤ Fintype.card ι)
    (G : ι → ι → Prop)
    (hit : ∀ A B : Finset ι, k ≤ A.card → k ≤ B.card →
      ∃ i ∈ A, ∃ j ∈ B, G i j)
    (W : ι → ι → ℝ) (cheap : ∀ i j, G i j → ∀ t, W i j ≤ W i t)
    (π : Perm ι)
    (optimal : ∀ σ : Perm ι, ∑ i, W i (π i) ≤ ∑ i, W i (σ i)) :
    ∃ σ : Perm ι, σ ≠ π ∧ ∑ i, W i (π i) = ∑ i, W i (σ i) := by
  obtain ⟨σ, ne, h⟩ := alternative size G hit W cheap π
  exact ⟨σ, ne, le_antisymm (optimal σ) (sum_le_sum (fun i _ => h i))⟩

/-- A surviving portion of a single diagonal after weights only rise. -/
theorem surviving (x : ι → ℝ) (distinct : Function.Injective x) (c : ℝ)
    (W : ι → ι → ℝ) (raised : ∀ i j, (x i - x j - c)^2 ≤ W i j)
    (kept : ∀ i, W i i = c^2)
    (π : Perm ι) (moved : ∃ i, π i ≠ i) :
    ∑ i, W i i < ∑ i, W i (π i) := by
  obtain ⟨j, hj⟩ := moved
  have pos : 0 < ∑ i, (x i - x (π i))^2 := by
    apply sum_pos' (fun i _ => sq_nonneg _)
    refine ⟨j, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
    exact fun he => hj (distinct he.symm)
  have cancel : (∑ i, (x i - x (π i))) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp π x, sub_self]
  calc
    _ = ∑ _i : ι, c^2 := sum_congr rfl (fun i _ => kept i)
    _ < (∑ i, (x i - x (π i))^2) - 2*c*(∑ i, (x i - x (π i))) + ∑ _i : ι, c^2 := by
      rw [cancel, mul_zero, sub_zero]
      exact lt_add_of_pos_left _ pos
    _ = ∑ i, (x i - x (π i) - c)^2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := sum_le_sum (fun i _ => raised i _)

/-- The strict inequality in (3.2). -/
theorem selector (b b' : ι → ℤ) (sphere : ∑ i, b i ^ 2 = ∑ i, b' i ^ 2)
    (different : b ≠ b') :
    ∑ i, (-b i) * b i < ∑ i, (-b i) * b' i := by
  have pos : 0 < ∑ i, (b i - b' i)^2 := by
    apply sum_pos' (fun i _ => sq_nonneg _)
    have witness : ∃ i, b i ≠ b' i := by
      by_contra! h
      exact different (funext h)
    obtain ⟨i, hi⟩ := witness
    exact ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have identity : (∑ i, (b i - b' i)^2) =
      2 * ((∑ i, (-b i) * b' i) - ∑ i, (-b i) * b i) +
      (∑ i, b' i ^ 2) - ∑ i, b i ^ 2 := by
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  omega
end Tropical23
