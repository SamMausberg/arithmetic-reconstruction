import Arithmetic.Bases.Exchanges.RotaTreeFour
import Arithmetic.Bases.Exchanges.RotaTreeCost

/-!
# Quadratic control for four children

The same numerical bound works for all choices of forbidden rows. We use a
majorant indexed by column and request only. This avoids enlarging the
budget when exclusions are inherited differently by different children.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Four
open Finset Tree

variable {ι : Type*} [Fintype ι]

abbrev Forest (ι : Type*) [Fintype ι] := ι → Option ι → ι → ι → Law (Set ι)

def Small (D : Forest ι) : Prop :=
  ∀ w : ι → ℝ, (∀ q, 0 ≤ w q) → ∃ f : ι → Option ι → ℝ,
    (∀ j k r t, cost (D j k r t) w ^ 2 ≤ f j k) ∧
    (∀ j, 1600 * (∑ k, f j k) ≤ ∑ q, w q ^ 2)

def Thin (μ : Law (Set ι)) : Prop := ∑ q, hit μ q ^ 2 ≤ 1 / 1600

variable {D : Forest ι}

lemma Small.single (h : Small D) (j : ι) (k : Option ι) (r t : ι) (w : ι → ℝ)
    (hw : ∀ q, 0 ≤ w q) : 1600 * cost (D j k r t) w ^ 2 ≤ ∑ q, w q ^ 2 := by
  obtain ⟨f,hf,hu⟩ := h w hw
  have hn (k : Option ι) : 0 ≤ f j k := (sq_nonneg _).trans (hf j k r t)
  exact (mul_le_mul_of_nonneg_left
    ((hf j k r t).trans (single_le_sum (f := f j) (fun i _ ↦ hn i) (mem_univ k)))
    (by norm_num : (0:ℝ) ≤ 1600)).trans (hu j)

lemma Small.thin (h : Small D) (j : ι) (k : Option ι) (r t : ι) :
    Thin (D j k r t) := by
  have he := h.single j k r t _ (hit_nonneg (D j k r t))
  rw [cost_eq] at he
  simp only [← sq] at he
  unfold Thin
  nlinarith only [he]

lemma Thin.hit_le {μ : Law (Set ι)} (h : Thin μ) (q : ι) :
    hit μ q ≤ 1 / 40 := by
  have hq := (single_le_sum (f := fun u ↦ hit μ u ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ q)).trans h
  nlinarith only [hq]

lemma Thin.avoid {μ : Law (Set ι)} (h : Thin μ) (j l m p : ι) :
    μ.prob (fun A ↦ ¬ Disjoint ({j,l,m,p} : Set ι) A) ≤ 4/40 := by
  have hu : μ.prob (fun A ↦ ¬ Disjoint ({j,l,m,p} : Set ι) A) ≤
      hit μ j + (hit μ l + (hit μ m + hit μ p)) := by
    refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl
      (μ.prob_or_le (fun A ↦ m ∈ A) (fun A ↦ p ∈ A))))
    refine le_trans ?_ (add_le_add le_rfl (μ.prob_or_le (fun A ↦ l ∈ A)
      (fun A ↦ m ∈ A ∨ p ∈ A)))
    refine le_trans ?_ (μ.prob_or_le (fun A ↦ j ∈ A) (fun A ↦ l ∈ A ∨ m ∈ A ∨ p ∈ A))
    apply μ.prob_mono
    intro A hA
    by_contra hnone
    apply hA
    simp [Set.disjoint_left] at hnone ⊢
    exact ⟨hnone.1,hnone.2.1,hnone.2.2.1,hnone.2.2.2⟩
  linarith only [hu,h.hit_le j,h.hit_le l,h.hit_le m,h.hit_le p]

variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]

lemma overlap (μ : Law Ω) (ν : Law Ψ) (f : Ω → Set ι) (g : Ψ → Set ι) (b : ℝ)
    (hμ : ∑ q, μ.prob (fun x ↦ q ∈ f x) ^ 2 ≤ b)
    (hν : ∑ q, ν.prob (fun x ↦ q ∈ g x) ^ 2 ≤ b) :
    (independent μ ν).prob (fun z ↦ ¬ Disjoint (f z.1) (g z.2)) ≤ b := by
  let ρ := independent μ ν
  have hρ := ρ.prob_exists_le (fun q z ↦ q ∈ f z.1 ∧ q ∈ g z.2)
  refine le_trans (ρ.prob_mono ?_) (hρ.trans ?_)
  · intro z hz
    exact Set.not_disjoint_iff.mp hz
  have he (q : ι) : ρ.prob (fun z ↦ q ∈ f z.1 ∧ q ∈ g z.2) ≤
      (μ.prob (fun x ↦ q ∈ f x) ^ 2 + ν.prob (fun x ↦ q ∈ g x) ^ 2) * (1/2) := by
    rw [show ρ.prob (fun z ↦ q ∈ f z.1 ∧ q ∈ g z.2) =
      μ.prob (fun x ↦ q ∈ f x) * ν.prob (fun x ↦ q ∈ g x) from
      independent_and _ _ (fun x ↦ q ∈ f x) (fun x ↦ q ∈ g x)]
    nlinarith only [sq_nonneg (μ.prob (fun x ↦ q ∈ f x) - ν.prob (fun x ↦ q ∈ g x))]
  refine (sum_le_sum (s := univ) fun q _ ↦ he q).trans ?_
  rw [← sum_mul, sum_add_distrib]
  linarith only [hμ,hν]

lemma pair_union (μ : Law Ω) (ν : Law Ψ) (P : Ω → Prop) (Q : Ψ → Prop)
    (R : Ω → Ψ → Prop) : (independent μ ν).prob
      (fun z ↦ ¬ (P z.1 ∧ Q z.2 ∧ R z.1 z.2)) ≤
      μ.prob (fun x ↦ ¬ P x) + (ν.prob (fun x ↦ ¬ Q x) +
        (independent μ ν).prob (fun z ↦ ¬ R z.1 z.2)) := by
  let ρ := independent μ ν
  rw [← independent_left μ ν (fun x ↦ ¬ P x), ← independent_right μ ν (fun x ↦ ¬ Q x)]
  refine le_trans ?_ (add_le_add le_rfl (ρ.prob_or_le (fun z ↦ ¬ Q z.2)
    (fun z ↦ ¬ R z.1 z.2)))
  refine le_trans ?_ (ρ.prob_or_le (fun z ↦ ¬ P z.1) (fun z ↦ ¬ Q z.2 ∨ ¬ R z.1 z.2))
  apply ρ.prob_mono
  intro z hz
  by_contra! hn
  exact hz hn

abbrev Duo (ι : Type*) := Set ι × Set ι
abbrev Quad (ι : Type*) := Duo ι × Duo ι
def merged (z : Duo ι) := z.1 ∪ z.2
def clear (V : Set ι) (z : Duo ι) : Prop :=
  Disjoint V z.1 ∧ Disjoint V z.2 ∧ Disjoint z.1 z.2
def compatible (V : Set ι) (z : Quad ι) : Prop :=
  clear V z.1 ∧ clear V z.2 ∧ Disjoint (merged z.1) (merged z.2)

variable {μ ν ξ η : Law (Set ι)}

lemma thin_pair (hμ : Thin μ) (hν : Thin ν) :
    ∑ q, (independent μ ν).prob (fun x ↦ q ∈ merged x) ^ 2 ≤ 4 / 1600 := by
  have he (q : ι) : (independent μ ν).prob (fun x ↦ q ∈ merged x) ^ 2 ≤
      2 * (hit μ q ^ 2 + hit ν q ^ 2) := by
    have hu := (independent μ ν).prob_or_le (fun z ↦ q ∈ z.1) (fun z ↦ q ∈ z.2)
    rw [independent_left μ ν (fun A ↦ q ∈ A), independent_right μ ν (fun A ↦ q ∈ A)] at hu
    have hn := (independent μ ν).const_le_avg (f := fun x ↦ bit (q ∈ merged x))
      (fun _ ↦ bit_nonneg _)
    apply (pow_le_pow_left₀ hn hu 2).trans
    unfold hit
    nlinarith only [sq_nonneg (μ.prob (fun A ↦ q ∈ A) - ν.prob (fun A ↦ q ∈ A))]
  refine (sum_le_sum (s := univ) fun q _ ↦ he q).trans ?_
  rw [← mul_sum, sum_add_distrib]
  unfold Thin at *
  linarith only [hμ,hν]

lemma thin_clear (hμ : Thin μ) (hν : Thin ν) (j l m p : ι) :
    (independent μ ν).prob (fun z ↦ ¬ clear {j,l,m,p} z) ≤ 8/40 + 1/1600 := by
  refine (pair_union μ ν (Disjoint ({j,l,m,p} : Set ι)) (Disjoint ({j,l,m,p} : Set ι))
    Disjoint).trans ?_
  have hu := overlap μ ν id id _ hμ hν
  simp only [id_eq] at hu
  linarith only [hu,hμ.avoid j l m p,hν.avoid j l m p]

lemma accept (hμ : Thin μ) (hν : Thin ν) (hξ : Thin ξ) (hη : Thin η) (j l m p : ι) :
    1/2 ≤ (independent (independent μ ν) (independent ξ η)).prob (compatible {j,l,m,p}) := by
  have hu := pair_union (independent μ ν) (independent ξ η) (clear {j,l,m,p})
    (clear {j,l,m,p}) (fun x y ↦ Disjoint (merged x) (merged y))
  change (independent (independent μ ν) (independent ξ η)).prob
    (fun z ↦ ¬ compatible {j,l,m,p} z) ≤ _ at hu
  rw [prob_compl] at hu
  have hx := overlap (independent μ ν) (independent ξ η) merged merged _
    (thin_pair hμ hν) (thin_pair hξ hη)
  linarith only [hu,hx,thin_clear hμ hν j l m p,thin_clear hξ hη j l m p]

end Rota.Girth.Four
