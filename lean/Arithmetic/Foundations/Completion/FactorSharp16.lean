import Mathlib.Data.Real.StarOrdered
import Arithmetic.Foundations.Completion.Factor16
import Arithmetic.Foundations.Completion.FactorLower16
import Arithmetic.Foundations.Completion.Lower16

/-!
# Exact cutoff for real factor analysis

This file joins the arbitrary-field upper bound, the explicit real
coordinate construction and the independent dimension lower bound.
Membership means an equality of matrices with strictly positive noise.
-/

noncomputable section
namespace FactorSharp16

open Matrix

/-- The least local test size, using natural-number division. -/
def cutoff (m : ℕ) := (m+3)^2 / 4

section Covariances

variable {I : Type*} [DecidableEq I]

/-- A covariance matrix with m factors and strictly positive noise. -/
def Model (m : ℕ) (A : Matrix I I ℝ) : Prop :=
  ∃ (d : I → ℝ) (Γ : Matrix I (Fin m) ℝ),
    (∀ i, 0 < d i) ∧ A = diagonal d + Γ * Γᵀ

lemma positive [Fintype I] {m : ℕ} {A : Matrix I I ℝ}
    (h : Model m A) : A.PosDef := by
  obtain ⟨d, Γ, hd, rfl⟩ := h
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.diagonal hd).add_posSemidef (posSemidef_self_mul_conjTranspose Γ)

lemma rows_iff (m : ℕ) (A : Matrix I I ℝ) :
    Model m A ↔ ∃ u : I → Fin m → ℝ,
      (∀ i, u i ⬝ᵥ u i < A i i) ∧
      ∀ i j, i ≠ j → u i ⬝ᵥ u j = A i j := by
  constructor
  · rintro ⟨d,Γ,hd,rfl⟩
    refine ⟨fun i => Γ i,?_,?_⟩
    · intro i
      rw [add_apply, diagonal_apply_eq]
      exact lt_add_of_pos_left _ (hd i)
    · intro i j hij
      rw [add_apply, diagonal_apply_ne _ hij, zero_add]
      rfl
  · rintro ⟨u,hu,hpair⟩
    refine ⟨fun i => A i i - u i ⬝ᵥ u i, of u, fun i => sub_pos.mpr (hu i), ?_⟩
    ext i j
    rw [add_apply]
    by_cases he : i=j
    · subst j
      rw [diagonal_apply_eq]
      exact (sub_add_cancel _ (u i ⬝ᵥ u i)).symm
    rw [diagonal_apply_ne _ he, zero_add]
    exact (hpair i j he).symm

/-- A principal restriction, indexed by the selected positions. -/
def principal (A : Matrix I I ℝ) (s : Finset I) : Matrix (↥s) (↥s) ℝ :=
  A.submatrix Subtype.val Subtype.val

lemma principal_iff (m : ℕ) (A : Matrix I I ℝ) (s : Finset I) :
    Model m (principal A s) ↔ ∃ u : I → Fin m → ℝ,
      (∀ i ∈ s, u i ⬝ᵥ u i < A i i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i ⬝ᵥ u j = A i j := by
  rw [rows_iff]
  constructor
  · rintro ⟨x,hx,hq⟩
    refine ⟨fun i => if hi : i ∈ s then x ⟨i,hi⟩ else 0,?_,?_⟩
    · intro i hi
      simp only [dif_pos hi]
      exact hx ⟨i,hi⟩
    · intro i hi j hj hij
      simp only [dif_pos hi, dif_pos hj]
      exact hq ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Subtype.val e))
  · rintro ⟨u,hu,hq⟩
    exact ⟨fun i => u i, fun i => hu i i.property, fun i j hij =>
      hq i i.property j j.property (fun e => hij (Subtype.ext e))⟩

def dot (m : ℕ) : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
  LinearMap.mk₂ ℝ dotProduct add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

variable [Fintype I]

/-- On any positive definite covariance matrix of order at least N,
testing the principal restrictions of order N suffices. -/
theorem sufficiency (m : ℕ) (A : Matrix I I ℝ) (hp : A.PosDef)
    (hN : cutoff m ≤ Fintype.card I) :
    Model m A ↔ ∀ s : Finset I, s.card = cutoff m → Model m (principal A s) := by
  constructor
  · intro h s _
    obtain ⟨u,hd,hq⟩ := (rows_iff m A).mp h
    exact (principal_iff m A s).mpr ⟨u, fun i _ => hd i, fun i _ j _ => hq i j⟩
  intro hall
  let D : Unit → LinearMap.BilinForm ℝ (Fin m → ℝ) := fun _ => dot m
  let S (i : I) := Set.Iio (A i i)
  have hD (k : Unit) : (D k).IsSymm := by
    constructor
    intro i j
    exact dotProduct_comm i j
  have hs (i j : I) : A i j = A j i := by
    simpa only [star_trivial] using hp.isHermitian.apply j i
  have dim (_ : Unit) : Module.finrank ℝ (Fin m → ℝ) ≤ m := by simp
  by_contra hn
  have fail : ¬Factor16.Realizable (Y := fun _ : Unit => Fin m → ℝ)
      D (fun i j => A i j) S Finset.univ := by
    rintro ⟨k,u,hu,hq⟩
    exact hn ((rows_iff m A).mpr ⟨u,fun i => hu i (Finset.mem_univ i),
      fun i j => hq i (Finset.mem_univ i) j (Finset.mem_univ j)⟩)
  obtain ⟨t,ht,hsize,hbad⟩ := Factor16.small_failure
    (Y := fun _ : Unit => Fin m → ℝ) D (fun i j => A i j) S hD hs m dim Finset.univ fail
  obtain ⟨s,hts,_,hcard⟩ := Finset.exists_subsuperset_card_eq ht
    (show t.card ≤ cutoff m from hsize) (by simpa only [Finset.card_univ] using hN)
  obtain ⟨u,hu,hq⟩ := (principal_iff m A s).mp (hall s hcard)
  exact hbad ⟨(),u,fun i hi => hu i (hts hi),fun i hi j hj => hq i (hts hi) j (hts hj)⟩

end Covariances
section Examples

open FactorLower16
variable (G L : Type*) [Fintype G] [Fintype L] [DecidableEq G] [DecidableEq L]

/-- Equal observation variance, pairings 2g−3 within groups and −2
between groups. -/
def covariance : Matrix (G × L) (G × L) ℝ :=
  of (fun p q => if p=q then variance G L else required p q)

theorem covariance_pos [Nonempty G] [Nonempty L] : (covariance G L).PosDef := by
  obtain ⟨o⟩ := ‹Nonempty G›
  obtain ⟨d⟩ := ‹Nonempty L›
  obtain ⟨u,hu,hq⟩ := full_fit o d
  apply positive (m := Fintype.card G + Fintype.card L - 2)
  apply (rows_iff _ _).mpr
  refine ⟨u,?_,?_⟩
  · intro p
    simpa only [covariance, of_apply, if_true] using hu p trivial
  · intro p q hpq
    rw [covariance, of_apply, if_neg hpq]
    exact hq p trivial q trivial hpq

theorem covariance_failure [Nonempty G] [Nonempty L] (m : ℕ)
    (h : m + 2 < Fintype.card G + Fintype.card L) :
    ¬Model m (covariance G L) := by
  intro hm
  obtain ⟨u,_,hp⟩ := (rows_iff m _).mp hm
  apply h.not_ge
  apply Lower16.coordinate_lower u
  intro p q hpq
  rw [hp p q hpq, covariance, of_apply, if_neg hpq]
  rfl

theorem proper_restrictions (hl : 2 ≤ Fintype.card L)
    (s : Finset (G × L)) (hs : s.card < Fintype.card (G × L)) :
    Model (Fintype.card G + Fintype.card L - 3) (principal (covariance G L) s) := by
  rw [← Finset.card_univ] at hs
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  obtain ⟨u,hu,hq⟩ := deletion_fit p hl
  have away (q : G × L) (h : q ∈ s) : q ≠ p := fun e => hp (e ▸ h)
  apply (principal_iff _ _ _).mpr
  refine ⟨u,?_,?_⟩
  · intro q h
    simpa only [covariance, of_apply, if_true] using hu q (away q h)
  · intro q h r hr hne
    rw [covariance, of_apply, if_neg hne]
    exact hq q (away q h) r (away r hr) hne

end Examples

lemma balanced (m : ℕ) : ((m+3)/2)*((m+4)/2) = cutoff m := by
  let g := (m+3)/2
  let l := (m+4)/2
  have ha : m+3 = g+l := by unfold g l; omega
  have hb : l=g ∨ l=g+1 := by unfold g l; omega
  change g*l = (m+3)^2/4
  rw [ha]
  rcases hb with h | h
  · rw [h,show (g+g)^2=4*(g*g) by ring]
    omega
  · rw [h,show (g+(g+1))^2=4*(g*(g+1))+1 by ring]
    omega

/-- Every budget m, including zero, has a positive definite witness on
exactly N variables. All proper principal restrictions fit the model. -/
theorem necessity (m : ℕ) :
    ∃ g l : ℕ, Fintype.card (Fin g × Fin l) = cutoff m ∧
      ∃ A : Matrix (Fin g × Fin l) (Fin g × Fin l) ℝ,
        A.PosDef ∧ ¬Model m A ∧
        ∀ s : Finset (Fin g × Fin l), s.card < cutoff m →
          Model m (principal A s) := by
  let g := (m+3)/2
  let l := (m+4)/2
  have hc : Fintype.card (Fin g × Fin l) = cutoff m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact balanced m
  have hdim : Fintype.card (Fin g) + Fintype.card (Fin l) = m+3 := by
    rw [Fintype.card_fin, Fintype.card_fin]
    unfold g l
    omega
  have hl : 2 ≤ Fintype.card (Fin l) := by
    rw [Fintype.card_fin]
    unfold l
    omega
  letI : Nonempty (Fin g) := ⟨⟨0,by unfold g; omega⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0,by unfold l; omega⟩⟩
  refine ⟨g,l,hc,covariance (Fin g) (Fin l),covariance_pos _ _,
    covariance_failure _ _ m (by omega),?_⟩
  intro s hs
  rw [← hc] at hs
  have h := proper_restrictions _ _ hl s hs
  rw [hdim, Nat.add_sub_cancel] at h
  exact h

/-- The test size k works for every finite positive definite matrix
with at least k rows. -/
def TestSize (m k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℝ), A.PosDef →
    k ≤ Fintype.card I →
    (Model m A ↔ ∀ s : Finset I, s.card = k → Model m (principal A s))

/-- The exact least test size for real factor analysis. -/
theorem least_test_size (m : ℕ) : IsLeast {k | TestSize m k} ((m+3)^2/4) := by
  constructor
  · intro I _ _ A hp hcard
    exact sufficiency m A hp hcard
  · intro k hk
    change TestSize m k at hk
    change cutoff m ≤ k
    by_contra! hlt
    obtain ⟨g,l,hsize,A,hp,hfail,hlocal⟩ := necessity m
    apply hfail
    apply (hk _ A hp (hsize.symm ▸ hlt.le)).mpr
    intro s hs
    exact hlocal s (hs ▸ hlt)

end FactorSharp16
