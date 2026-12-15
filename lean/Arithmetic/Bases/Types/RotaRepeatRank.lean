import Mathlib.Algebra.BigOperators.Ring.Finset
import Arithmetic.Bases.Binary.RotaBinaryMatroid
import Arithmetic.Bases.Binary.RotaBinaryPartition
import Arithmetic.Bases.Arrays.RotaRegularSplit
import Arithmetic.Bases.Arrays.RotaExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeated types and rank comparisons

We use finite sets of points even when the ambient matroid is infinite.
The comparisons only use monotonicity and submodularity. The parameter
of a cover is the number of projected bases that its rank sum pays for.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

structure Bound (R : Rank α) (n : ℕ) : Prop where
  cap : ∀ X, R X ≤ X.card
  top : ∀ X, R X ≤ n

structure Basis (R : Rank α) (n : ℕ) (A : Finset α) : Prop where
  size : A.card = n
  rank : R A = n

def freq (P : ι → Finset α) (x : α) : ℕ := ∑ j, if x ∈ P j then 1 else 0

structure Profile (A : Finset α) (P : ι → Finset α) (t l : ℕ) : Prop where
  sub : ∀ j, P j ⊆ A
  size : ∀ j, (P j).card = l
  count : ∀ x ∈ A, freq P x = t

def Covers (R : Rank α) (n : ℕ) (P : ι → Finset α) (t : ℕ) : Prop :=
  ∀ F : Finset α, t * (n - R F) ≤ ∑ j, (R.contract F) (P j)

lemma Bound.union (h : Bound R n) (X Y : Finset α) : R (X ∪ Y) ≤ R X + Y.card :=
  (R.subadd X Y).trans (Nat.add_le_add_left (h.cap _) _)

lemma Basis.subrank (h : Basis R n A) (hr : Bound R n) (hX : X ⊆ A) : R X = X.card := by
  have h1 := hr.union X (A \ X)
  rw [union_sdiff_of_subset hX,h.rank] at h1
  have h2 := card_sdiff_add_card_eq_card hX
  rw [h.size] at h2
  exact le_antisymm (hr.cap X) (by omega)

lemma rank_project (h : R A = n) (hr : Bound R n) (F : Finset α) :
    (R.contract F) A = n - R F := by
  have hu : R (F ∪ A) = n := (hr.top _).antisymm (h ▸ R.mono subset_union_right)
  rw [Rank.contract_apply,hu]

lemma Profile.reindex (h : Profile A P t l) (e : κ ≃ ι) : Profile A (P ∘ e) t l := by
  refine ⟨fun _ ↦ h.sub _, fun _ ↦ h.size _, ?_⟩
  intro x hx
  rw [← h.count x hx]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

lemma Covers.reindex (h : Covers R n P t) (e : κ ≃ ι) : Covers R n (P ∘ e) t := by
  intro F
  refine (h F).trans_eq ?_
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

/-- The rank analogue of the uniform cover inequality. -/
lemma rank_cover (R : Rank α) (h : ∀ x ∈ X, t ≤ freq P x) :
    t * R X ≤ ∑ i, R (P i) := by
  suffices t * R X ≤ ∑ i, R (P i ∩ X) from
    this.trans (sum_le_sum (fun _ _ ↦ R.mono inter_subset_left))
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih =>
    have hi := ih (fun y hy ↦ h y (mem_insert_of_mem hy))
    let w := R (insert x X) - R X
    have hw : R (insert x X) = R X + w :=
      (Nat.add_sub_of_le (R.mono (subset_insert x X))).symm
    have hp (i : ι) : R (P i ∩ X) + (if x ∈ P i then 1 else 0) * w ≤
        R (P i ∩ insert x X) := by
      by_cases hu : x ∈ P i
      · have he : P i ∩ insert x X = insert x (P i ∩ X) := by ext; simp; grind
        rw [he,if_pos hu,one_mul]
        have hm := R.marginal (show P i ∩ X ⊆ X from inter_subset_right) {x}
        simp only [union_singleton] at hm
        omega
      · rw [if_neg hu,zero_mul,add_zero]
        exact R.mono (fun y hy ↦ mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_insert_of_mem (mem_inter.mp hy).2⟩)
    have hs := sum_le_sum (s := univ) (fun i _ ↦ hp i)
    rw [sum_add_distrib,← sum_mul] at hs
    rw [hw,mul_add]
    exact (Nat.add_le_add hi (Nat.mul_le_mul_right w (h x (mem_insert_self _ _)))).trans hs

/-- Coverage by two multiplicities. The excess lies on a specified subfamily. -/
lemma rank_cover_extra (R : Rank α) (hy : Y ⊆ X) (hx : ∀ x ∈ X, t ≤ freq P x)
    (he : ∀ x ∈ Y, t + s ≤ freq P x) :
    t * R X + s * R Y ≤ ∑ i, R (P i) := by
  have h₁ : (t+s) * R Y ≤ ∑ i, R (P i ∩ Y) := by
    refine rank_cover R ?_
    intro x hm
    simpa [freq,hm] using he x hm
  have h₂ := rank_cover (R.contract Y) hx
  have h₃ (i : ι) : R (P i ∩ Y) + (R.contract Y) (P i) ≤ R (P i) := by
    have hh := R.sub (P i) Y
    have hq := R.contract_add Y (P i)
    rw [union_comm] at hq
    omega
  have h₄ : (t+s)*R Y + t*(R.contract Y) X ≤ ∑ i, R (P i) := (Nat.add_le_add h₁ h₂).trans (by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ ↦ h₃ i))
  have hq := R.contract_add Y X
  rw [union_eq_right.mpr hy] at hq
  rw [← hq,mul_add]
  rw [add_mul] at h₄
  omega

lemma Profile.covers (h : Profile A P t l) (hr : Bound R n) (ha : Basis R n A) :
    Covers R n P t := by
  intro F
  rw [← rank_project ha.rank hr F]
  exact rank_cover _ (fun x hx ↦ (h.count x hx).ge)

lemma pair_cover (hr : Bound R n) (h : Covers R n P t) (U : ι × Bool → Finset α)
    (hsub : ∀ i b, P i ⊆ U (i,b)) (hfull : ∀ i, R (U (i,true) ∪ U (i,false)) = n) :
    Covers R n U (Fintype.card ι + t) := by
  intro F
  rw [Fintype.sum_prod_type,add_mul]
  simp_rw [Fintype.sum_bool]
  have hs : Fintype.card ι * (n - R F) = ∑ _ : ι, (n - R F) := by simp
  rw [hs]
  refine (Nat.add_le_add_left (h F) _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← rank_project (hfull i) hr F,add_comm]
  exact (Nat.add_le_add_right ((R.contract F).mono
    (subset_inter (hsub i _) (hsub i _))) _).trans ((R.contract F).sub _ _)

end Rota.Repeat
