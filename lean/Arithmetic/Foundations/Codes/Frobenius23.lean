import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Frobenius conjugates of a rank-metric code

Two finite arguments from §1. First, a density estimate checked on fixed
subspaces only controls the packing of a whole semilinear orbit. Second,
the surviving monomials in disjoint blocks satisfy a product bound.
The rationality of Frobenius-fixed subspaces and the reduction from
polynomial evaluation to the monomial count are given in the paper.
-/

noncomputable section
open Module Submodule Finset
open scoped Classical
namespace Frobenius23

section SourceStatement

/-! Guo–Xing–Yuan–Zhang, Conjecture 8.1, with Zullo's quantifiers
(Conjecture 1.1 and Definition 2.3). These are statements, not hypotheses
or axioms for the theorems below. -/

variable (K : Type) [Field K] {E : Type} [Field E] [Algebra K E]
variable {k n N : ℕ}

/-- The independent-column characterization in Zullo's Lemma 2.1(2). -/
def IsMRD (G : Matrix (Fin k) (Fin N) E) : Prop :=
  ∀ A : Matrix (Fin N) (Fin k) K, LinearIndependent K A.col →
    (G * A.map (algebraMap K E)).det ≠ 0

/-- The generic kernel condition, including the smaller subspaces. -/
def GenericPattern (W : Fin k → Submodule K (Fin n → K)) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → finrank K ↥(I.inf W) ≤ k - I.card

/-- Changing the row basis makes row i vanish on the prescribed space. -/
def Attains (G : Matrix (Fin k) (Fin n) E)
    (W : Fin k → Submodule K (Fin n → K)) : Prop :=
  ∃ L : Matrix (Fin k) (Fin k) E, L.det ≠ 0 ∧
    ∀ i, ∀ x ∈ W i, (L * G).mulVec (algebraMap K E ∘ x) i = 0

/-- All orders. Every list has at most k distinct nonzero entries. -/
def AllKernelPatterns (G : Matrix (Fin k) (Fin n) E) : Prop :=
  IsMRD K G ∧ ∀ W, GenericPattern K W → Attains K G W

variable [Fintype K]

/-- The uniform sample space of full column rank base-field matrices. -/
def samples (N n : ℕ) : Finset (Matrix (Fin N) (Fin n) K) :=
  univ.filter (fun A => LinearIndependent K A.col)

def failures (n : ℕ) (G : Matrix (Fin k) (Fin N) E) :
    Finset (Matrix (Fin N) (Fin n) K) :=
  (samples K N n).filter (fun A => ¬ AllKernelPatterns K (G * A.map (algebraMap K E)))

/-- Ultimate GM–MRD at fixed K, k and n. The reciprocal tolerance R is
chosen before the length threshold, itself uniform in the extension and code. -/
def UltimateGMMRD (k n : ℕ) : Prop :=
  2 ≤ k → k < n → ∀ R : ℕ, 0 < R → ∃ N₀ : ℕ, n ≤ N₀ ∧
    ∀ N ≥ N₀, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F],
      N ≤ finrank K F → ∀ G : Matrix (Fin k) (Fin N) F, IsMRD K G →
        R * (failures K n G).card ≤ (samples K N n).card

end SourceStatement

section Orbit

variable {E V ι : Type*} [Field E] [AddCommGroup V] [Module E V]
variable [Fintype V] [Fintype ι]

local instance : Fintype (Submodule E V) :=
  Fintype.ofInjective (fun U => (U : Set V)) SetLike.coe_injective

/-- A supermodular function invariant under a lattice symmetry attains its
maximum at a fixed point. Choose a maximizer of greatest dimension. -/
theorem fixed_maximizer (f : Submodule E V → ℤ)
    (h : ∀ T U, f T + f U ≤ f (T ⊔ U) + f (T ⊓ U))
    (σ : Submodule E V ≃o Submodule E V) (hinv : ∀ T, f (σ T) = f T)
    (hdim : ∀ T, finrank E (σ T) = finrank E T) :
    ∃ T, σ T = T ∧ ∀ U, f U ≤ f T := by
  obtain ⟨P, _, hp⟩ := exists_max_image univ f univ_nonempty
  let S := univ.filter (fun T => f T = f P)
  obtain ⟨T, ht, htmax⟩ := exists_max_image S (fun T => finrank E T)
    ⟨P, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have he : f T = f P := (mem_filter.mp ht).2
  have hm (U) : f U ≤ f T := (hp U (mem_univ _)).trans_eq he.symm
  have hs : T ⊔ σ T ∈ S := by
    have h₁ := h T (σ T)
    rw [hinv] at h₁
    have h₂ := hm (T ⊓ σ T)
    have h₃ := hm (T ⊔ σ T)
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hT : T = T ⊔ σ T := eq_of_le_of_finrank_le le_sup_left (htmax _ hs)
  have hle : σ T ≤ T := (le_sup_right (a := T) (b := σ T)).trans_eq hT.symm
  exact ⟨T, eq_of_le_of_finrank_le hle (hdim T).ge, hm⟩

private lemma supermodular_intersection (P T U : Submodule E V) :
    finrank E ↥(P ⊓ T) + finrank E ↥(P ⊓ U) ≤
      finrank E ↥(P ⊓ (T ⊔ U)) + finrank E ↥(P ⊓ (T ⊓ U)) := by
  have hs : (P ⊓ T) ⊔ (P ⊓ U) ≤ P ⊓ (T ⊔ U) :=
    sup_le (inf_le_inf_left P le_sup_left) (inf_le_inf_left P le_sup_right)
  have hi : (P ⊓ T) ⊓ (P ⊓ U) = P ⊓ (T ⊓ U) := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [← finrank_sup_add_finrank_inf_eq, hi]
  exact Nat.add_le_add_right (finrank_mono hs) _

/-- Test only fixed spaces. In the paper σ is coordinate Frobenius, the
family C is its orbit, and the projection criterion gives the last premise. -/
theorem orbit_density (C : ι → Submodule E V) (σ : Submodule E V ≃o Submodule E V)
    (π : Equiv.Perm ι) (hσ : ∀ i, σ (C i) = C (π i))
    (hdim : ∀ T, finrank E (σ T) = finrank E T) (d k : ℕ)
    (hfixed : ∀ T, σ T = T → ∀ i, d * finrank E ↥(C i ⊓ T) ≤ k * finrank E T)
    (U : Submodule E V) :
    d * (∑ i, finrank E ↥(C i ⊓ U)) ≤ Fintype.card ι * k * finrank E U := by
  let mass := fun T : Submodule E V => ∑ i, finrank E ↥(C i ⊓ T)
  let f := fun T : Submodule E V =>
    (↑(d * mass T) : ℤ) - ↑(Fintype.card ι * k * finrank E T)
  have hsuper (T W) : f T + f W ≤ f (T ⊔ W) + f (T ⊓ W) := by
    have hmass : mass T + mass W ≤ mass (T ⊔ W) + mass (T ⊓ W) := by
      unfold mass
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum (fun i _ => supermodular_intersection (C i) T W)
    have h₁ := Nat.mul_le_mul_left d hmass
    have h₂ := congrArg (fun n => Fintype.card ι * k * n) (finrank_sup_add_finrank_inf_eq T W)
    dsimp only at h₂
    simp only [mul_add] at h₁ h₂
    unfold f
    omega
  have hinv (T) : f (σ T) = f T := by
    have hmass : mass (σ T) = mass T := by
      unfold mass
      rw [← Equiv.sum_comp π (fun i => finrank E ↥(C i ⊓ σ T))]
      apply sum_congr rfl
      intro i _
      rw [← hσ, ← σ.map_inf, hdim]
    unfold f
    rw [hmass, hdim]
  obtain ⟨T, ht, hmax⟩ := fixed_maximizer f hsuper σ hinv hdim
  have hT : d * mass T ≤ Fintype.card ι * k * finrank E T := by
    unfold mass
    rw [Finset.mul_sum]
    apply (sum_le_sum (s := univ) (fun i _ => hfixed T ht i)).trans
    rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
  have h := hmax U
  unfold f at h
  change d * mass U ≤ _
  omega

/-- A maximal selection with direct sum meets every member. The dimension
identity states directly that all the selected rows are independent. -/
theorem pack_conjugates [Nonempty ι] (C : ι → Submodule E V)
    (σ : Submodule E V ≃o Submodule E V) (π : Equiv.Perm ι) (hσ : ∀ i, σ (C i) = C (π i))
    (hdim : ∀ T, finrank E (σ T) = finrank E T) (d k : ℕ) (hk : 0 < k)
    (hc : ∀ i, finrank E (C i) = k)
    (hfixed : ∀ T, σ T = T → ∀ i, d * finrank E ↥(C i ⊓ T) ≤ k * finrank E T) :
    ∃ S : Finset ι, finrank E ↥(S.sup C) = S.card * k ∧ d ≤ S.card * k^2 := by
  let A := univ.filter (fun S : Finset ι => finrank E ↥(S.sup C) = S.card * k)
  have ha : ∅ ∈ A := by simp [A]
  obtain ⟨S, hs, hmax⟩ := exists_max_image A Finset.card ⟨∅, ha⟩
  replace hs := (mem_filter.mp hs).2
  have hmeet (i : ι) : 1 ≤ finrank E ↥(C i ⊓ S.sup C) := by
    by_contra! h
    have hi : i ∉ S := by
      intro hi
      rw [inf_eq_left.mpr (Finset.le_sup hi), hc] at h
      omega
    have hdim' := finrank_sup_add_finrank_inf_eq (C i) (S.sup C)
    rw [hc, hs] at hdim'
    have hmem : insert i S ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [sup_insert, card_insert_of_notMem hi, add_mul, one_mul]
      omega
    have hlt := hmax _ hmem
    rw [card_insert_of_notMem hi] at hlt
    omega
  have hsum := sum_le_sum (s := univ) (fun i _ => hmeet i)
  rw [sum_const, card_univ, smul_eq_mul, mul_one] at hsum
  have h := (Nat.mul_le_mul_left d hsum).trans (orbit_density C σ π hσ hdim d k hfixed _)
  rw [hs] at h
  refine ⟨S, hs, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := ι))⟩
  calc
    _ = d * Fintype.card ι := mul_comm _ _
    _ ≤ _ := h
    _ = _ := by ring

end Orbit

section Monomials

variable {q k r : ℕ}

/-- Exponents smaller than q on every variable, avoiding a specified divisor. -/
def survivors (α : Fin k → Fin q) : Finset (Fin k → Fin q) :=
  univ.filter (fun β => ∃ i, β i < α i)

private lemma below_count (α : Fin k → Fin q) (i : Fin k) :
    (univ.filter (fun β : Fin k → Fin q => β i < α i)).card * q =
      (α i).val * q^k := by
  let S := fun j : Fin k => if j = i then Iio (α i) else univ
  have he : univ.filter (fun β : Fin k → Fin q => β i < α i) = Fintype.piFinset S := by
    ext β
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simp [h]
      · simp [hj]
    · intro h
      simpa using h i
  rw [he, Fintype.card_piFinset, ← Finset.mul_prod_erase _ (fun j => (S j).card)
    (mem_univ i)]
  have hprod : (∏ j ∈ univ.erase i, (S j).card) = ∏ _j ∈ univ.erase i, q := by
    refine prod_congr rfl ?_
    intro j hj
    simp [S, (mem_erase.mp hj).1]
  have hk : (∏ _j ∈ univ.erase i, q) * q = q^k := by
    rw [Finset.prod_erase_mul _ (fun _j : Fin k => q) (mem_univ i)]
    simp
  rw [mul_assoc, hprod, hk]
  simp [S]

/-- A degree D leading monomial leaves at most D/q of a block. -/
theorem one_block_count (α : Fin k → Fin q) :
    (survivors α).card * q ≤ (∑ i, (α i).val) * q^k := by
  let T := fun i => univ.filter (fun β : Fin k → Fin q => β i < α i)
  have hcover : survivors α ⊆ univ.biUnion T := by
    intro β h
    obtain ⟨i, hi⟩ := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  apply (Nat.mul_le_mul_right q ((card_le_card hcover).trans card_biUnion_le)).trans
  rw [Finset.sum_mul, Finset.sum_mul]
  exact sum_le_sum (fun i _ => (below_count α i).le)

/-- Exponents in disjoint blocks multiply even when point evaluations in
the different blocks are dependent. -/
theorem disjoint_block_count (α : Fin r → Fin k → Fin q) (D l : ℕ)
    (h : ∀ j, (∑ i, (α j i).val) ≤ D) :
    (Fintype.piFinset (fun j => survivors (α j))).card * q^l * q^r ≤
      D^r * q^(k*r+l) := by
  have he : (∏ j, (survivors (α j)).card * q) ≤ ∏ _j : Fin r, D * q^k := by
    exact Finset.prod_le_prod' (fun j _ =>
      (one_block_count (α j)).trans (Nat.mul_le_mul_right _ (h j)))
  rw [Finset.prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin, mul_pow] at he
  rw [Fintype.card_piFinset, mul_right_comm, pow_add, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ he

end Monomials
section Restore

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {u n : ℕ}

/-- Lemma 6.2, restoring one row. Before the row is restored a nonzero
solution may be chosen over a smaller field F. Two entries differ, and
the new row is linearly independent over exactly that field. Thus it
eliminates this solution, even though we measure dimension over E. -/
theorem restoring_row_lowers_dimension
    (S T : Submodule E (Fin u → Fin n → E)) (hsub : T ≤ S)
    (Y : Fin n → E) (hind : LinearIndependent F Y)
    (hrow : ∀ x ∈ T, ∀ i j, ∑ a, (x i a - x j a) * Y a = 0)
    (x : Fin u → Fin n → F) (hx : (fun i a => algebraMap F E (x i a)) ∈ S)
    (hdiff : ∃ i j, x i ≠ x j) :
    finrank E T < finrank E S := by
  apply finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne hsub ?_
  intro he
  obtain ⟨i, j, hij⟩ := hdiff
  have hvanish := hrow _ (he.symm ▸ hx) i j
  apply hij
  funext a
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp hind (fun b => x i b - x j b) _ a
  simpa only [Algebra.smul_def, map_sub] using hvanish

end Restore

end Frobenius23
