import Arithmetic.Bases.LabelledGirth.RotaGirthSeedBlocks
import Arithmetic.Bases.LabelledGirth.RotaGirthSeedChoice

/-!
# Quotient seeds for the simultaneous planting step

Each block has a common flat. Outside the ignored labels that flat is dense,
and no high-rank subflat can omit too few labels per unit rank lost.
-/
open scoped Classical

noncomputable section
namespace Rota.Girth

namespace Seed

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d a p : ℕ}
variable {M : Matroid α} {c : α → ι} {φ : ι → ι} {F D : ι → Set α}

private theorem cover_bound (Y : Set α) (I : Set ι) (A : ι → Set α)
    (k : ℕ) (ha : ∀ i, (A i).ncard ≤ k)
    (hc : ∀ x ∈ Y, ∃ i ∈ I, x ∈ A i) : Y.ncard ≤ I.ncard * k := by
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  calc
    _ ≤ (I.toFinset.biUnion fun i ↦ (A i).toFinset).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨i, hi, hxi⟩ := hc x (Set.mem_toFinset.mp hx)
      exact Finset.mem_biUnion.mpr ⟨i, Set.mem_toFinset.mpr hi, Set.mem_toFinset.mpr hxi⟩
    _ ≤ ∑ i ∈ I.toFinset, (A i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I.toFinset, k := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Set.ncard_eq_toFinset_card']
      exact ha i
    _ = _ := by simp

theorem cover_estimate {R : Set α} (hι : Fintype.card ι = n) (hα : Fintype.card α = n ^ 2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hrow : ∀ i, M.IsBase {x | c x = i}) (h : FeasibleEx n d p M c φ R F D) (j : ι) :
    n ^ 2 ≤ (F j \ (ignored c φ D j ∪ R)).ncard + p * d +
      (n * d + {i | φ i = φ j}.ncard * n + R.ncard) := by
  have hcor : ∀ i, n - rk M (F i) ≤ d := by
    intro i
    have := h.high i
    omega
  have hcard : ∀ i, (D i).ncard ≤ d := by
    intro i
    rw [Set.ncard_def, (h.base i).encard_eq_eRank, quotient_rank hM hr, ENat.toNat_coe]
    exact hcor i
  have hd : (⋃ i, D i).ncard ≤ n * d := by
    have hcov := cover_bound (⋃ i, D i) Set.univ D d hcard (by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, Set.mem_univ _, hi⟩)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, hι] at hcov
  let J := {i | φ i = φ j}
  have hb : {x | φ (c x) = φ j}.ncard ≤ J.ncard * n := by
    exact cover_bound _ J (fun i ↦ {x | c x = i}) n (fun i ↦ (base_ncard hM hr (hrow i)).le)
      (fun x hx ↦ ⟨c x, hx, rfl⟩)
  let Z := ignored c φ D j ∪ R
  have hz : Z.ncard ≤ n * d + J.ncard * n + R.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hd hb)) _)
  have hmiss : ((Set.univ \ F j) \ Z).ncard ≤ p * d :=
    (h.outside j).trans (Nat.mul_le_mul_left _ (hcor j))
  have hcov : Set.univ ⊆ (F j \ Z) ∪ ((Set.univ \ F j) \ Z) ∪ Z := by
    intro x _
    by_cases hx : x ∈ Z
    · exact Or.inr hx
    by_cases hf : x ∈ F j
    · exact Or.inl (Or.inl ⟨hf, hx⟩)
    · exact Or.inl (Or.inr ⟨⟨Set.mem_univ _, hf⟩, hx⟩)
  rw [← hα, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine (Set.ncard_le_ncard hcov).trans ((Set.ncard_union_le _ _).trans ?_)
  exact Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hmiss _)) hz

theorem denseEx {R : Set α} (hι : Fintype.card ι = n) (hα : Fintype.card α = n ^ 2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hrow : ∀ i, M.IsBase {x | c x = i}) (hbig : 100000*d ≤ n) (hR : R.ncard ≤ 2*n*d)
    (h : FeasibleEx n d (1001*n) M c φ R F D)
    (j : ι) (hblock : 4 * {i | φ i = φ j}.ncard ≤ n) :
    n^2 ≤ 4 * (F j \ (ignored c φ D j ∪ R)).ncard := by
  have hu := cover_estimate hι hα hM hr hrow h j
  nlinarith only [hu, hR, Nat.mul_le_mul_right n hbig, Nat.mul_le_mul_right n hblock,
    sq_nonneg n]

private theorem dense (hι : Fintype.card ι = n) (hα : Fintype.card α = n ^ 2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hrow : ∀ i, M.IsBase {x | c x = i})
    (hbig : 100 * a * d ≤ n) (hreserve : a * d * p ≤ n ^ 2)
    (h : Feasible n d p M c φ F D)
    (j : ι) (hblock : a * {i | φ i = φ j}.ncard ≤ n) :
    a * (F j \ ignored c φ D j).ncard + 3 * n ^ 2 ≥ a * n ^ 2 := by
  let J := {i | φ i = φ j}
  let Z := ignored c φ D j
  have htotal : n ^ 2 ≤ (F j \ Z).ncard + p * d + (n * d + J.ncard * n) := by
    simpa only [Set.union_empty, Set.ncard_empty, Nat.add_zero] using
      cover_estimate hι hα hM hr hrow h j
  have h1 : a * (p * d) ≤ n ^ 2 := by
    rw [show a * (p * d) = a * d * p by ring]
    exact hreserve
  have h2 : a * (n * d) ≤ n ^ 2 := by
    rw [Nat.mul_assoc] at hbig
    rw [Nat.mul_left_comm, Nat.pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 : a * (J.ncard * n) ≤ n ^ 2 := by
    rw [← Nat.mul_assoc, Nat.pow_two]
    exact Nat.mul_le_mul_right _ hblock
  have ha := Nat.mul_le_mul_left a htotal
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at ha
  change a * n ^ 2 ≤ a * (F j \ Z).ncard + 3 * n ^ 2
  omega

end Seed

/-- Simultaneous seeds: width, common flats, row bases and the two spread bounds. -/
theorem seed_of_size {α ι : Type*} [Fintype α] [Fintype ι] {n d a p : ℕ}
    {M : Matroid α} {c : α → ι} (hd : 0 < d) (ha : 0 < a)
    (hbig : 100 * a * d ≤ n) (hreserve : a * d * p ≤ n^2)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hrow : ∀ i, M.IsBase {x | c x = i}) :
    Nonempty (Seeds n d a p M c) := by
  obtain ⟨φ, hφ⟩ := Seed.blocks hι hd ha hbig
  obtain ⟨F, D, h, hsp⟩ := Seed.choice hM hr hrow φ d p
  exact ⟨{
    block := φ
    F := F
    D := D
    wide := fun j ↦ (hφ j).1
    common := h.common
    closed := h.closed
    high := h.high
    qrank := fun j ↦ Seed.quotient_rank hM hr (F j)
    row := h.row
    base := h.base
    spread := hsp
    size := fun j ↦ Seed.dense hι hα hM hr hrow hbig hreserve h j (hφ j).2
  }⟩

theorem seedAssertion (α ι : Type*) [Fintype α] [Fintype ι] : SeedAssertion α ι := by
  intro n d a b p s₀ t M c hpar hι hα hM hr _ hrow
  exact seed_of_size hpar.d_pos (by have := hpar.a_ge; omega) hpar.big hpar.reserve
    hι hα hM hr hrow

end Rota.Girth
