import Arithmetic.Rank.Expansion.RankExpanderJoint

/-!
Directed systems. The energy in the adjoint-closed tuple gives a gap
on projections, even if the original tuple has a nonselfadjoint
commutant. Only the forward maps enter the rank boundary.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

def closedTuple (U : ι → End ℂ V) : ι ⊕ ι → End ℂ V :=
  Sum.elim U (fun i => (U i).adjoint)

def RowBound [Fintype ι] (U : ι → End ℂ V) (m : ℝ) : Prop :=
  ∀ x, (∑ i, ‖(U i).adjoint x‖ ^ 2) ≤ m * ‖x‖ ^ 2

lemma closed_double (U : ι → End ℂ V) :
    closedTuple (doubled U) = doubled (closedTuple U) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact twice_adj (U i)

variable [Fintype ι] {m κ : ℝ}

lemma energy_closed (U : ι → End ℂ V) (X : Submodule ℂ V) :
    energy (closedTuple U) (proj X) = 2 * energy U (proj X) := by
  rw [energy,Fintype.sum_sum_type,energy,two_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  change hs2 ((U i).adjoint * proj X - proj X * (U i).adjoint) =
    hs2 (U i * proj X - proj X * U i)
  rw [← hs2_adjoint (U i * proj X - proj X * U i),map_sub,
    adjoint_mul,adjoint_mul,adjoint_proj,← neg_sub,hs2_neg]

lemma Gap.closed_projection (h : Gap (closedTuple U) κ) (hk : 0 < κ) :
    ProjectionGap U κ := by
  intro X
  obtain ⟨A,hA,he⟩ := h (proj X)
  refine ⟨symmPart A,symmPart_symm A,?_,?_⟩
  · intro i
    have h1 : Commute A (U i) := hA (.inl i)
    have h2 : Commute A.adjoint (U i) := by
      rw [← LinearMap.star_eq_adjoint,commute_star_comm,LinearMap.star_eq_adjoint]
      exact hA (.inr i)
    change symmPart A * U i = U i * symmPart A
    rw [symmPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h1.eq,h2.eq]
  · have hi : proj X - symmPart A = symmPart (proj X - A) := by
      rw [symmPart,symmPart,map_sub,adjoint_proj]
      module
    rw [hi]
    apply (mul_le_mul_of_nonneg_left (hs2_symmPart _) (by positivity :
      0 ≤ 4 * κ * Fintype.card ι)).trans
    rw [energy_closed,Fintype.card_sum,Nat.cast_add] at he
    linarith

lemma RowBound.double (h : RowBound U m) : RowBound (doubled U) m := by
  intro x
  simp only [doubled,twice_adj,WithLp.prod_norm_sq_eq_of_L2,sum_add_distrib,mul_add]
  exact add_le_add (h x.fst) (h x.snd)

lemma RowBound.charge (h : RowBound U m) (B : End ℂ V) :
    (∑ i, hs2 (B * U i)) ≤ m * hs2 B := by
  let b := stdOrthonormalBasis ℂ V
  have he : ∀ i, hs2 (B * U i) =
      ∑ j, ‖(U i).adjoint (B.adjoint (b j))‖^2 := by
    intro i
    rw [← hs2_adjoint,adjoint_mul,hs2_orthobasis _ b]
    rfl
  simp_rw [he]
  rw [← hs2_adjoint B,hs2_orthobasis _ b,sum_comm,mul_sum]
  exact sum_le_sum fun j _ => h _

def incoming (U : ι → End ℂ V) : End ℂ V := ∑ i, U i * (U i).adjoint
def outgoing (U : ι → End ℂ V) : End ℂ V := ∑ i, (U i).adjoint * U i
def moment (U : ι → End ℂ V) := incoming U - outgoing U

lemma moment_double (U : ι → End ℂ V) : moment (doubled U) = twice (moment U) := by
  have hm : ∀ A B : End ℂ V, twice A * twice B = twice (A*B) := fun _ _ => rfl
  simp only [moment,incoming,outgoing,doubled,twice_adj,hm,twice_sum]
  rfl

lemma Central.moment_commute {S : End ℂ V} (h : Central U S) :
    Commute S (moment U) := by
  have he : ∀ i, Commute S (U i * (U i).adjoint) :=
    fun i => (h i).1.mul_right (h i).2
  have hf : ∀ i, Commute S ((U i).adjoint * U i) :=
    fun i => (h i).2.mul_right (h i).1
  change S * moment U = moment U * S
  simp only [moment,incoming,outgoing,mul_sub,sub_mul,mul_sum,sum_mul,
    fun i => (he i).eq,fun i => (hf i).eq]

lemma tr_moment (U : ι → End ℂ V) : tr (moment U) = 0 := by
  unfold tr moment incoming outgoing
  rw [map_sub,map_sum,map_sum]
  have he : (∑ i, LinearMap.trace ℂ V (U i * (U i).adjoint)) =
      (∑ i, LinearMap.trace ℂ V ((U i).adjoint * U i)) :=
    sum_congr rfl fun _ _ => by rw [LinearMap.trace_mul_comm]
  rw [he,sub_self,Complex.zero_re]

end RankExpander
