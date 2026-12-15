import Arithmetic.Rank.Operators.RankChannelReserve

/-!
Trace preservation costs no rank distortion on the off-diagonal.
A dephased output compensates for possible low-rank cancellation.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
variable {I J β : Type*} [Fintype I] [Fintype J]

def count (J : Type*) [Fintype J] (t : ℕ) := Fintype.card (J × J) + (t+1)
def degree (J : Type*) [Fintype J] (t : ℕ) := Fintype.card (J × J) + count J t
def coeff (J : Type*) [Fintype J] (t : ℕ) : ℂ := (degree J t : ℂ)⁻¹

abbrev Target (I J : Type*) [Fintype J] (t : ℕ) :=
  (Two J ⊕ Two I) ⊕ (Fin (count J t) × Two I)

variable (F : Selector I J) (t : ℕ)

def make : Op (Two I) (Target I J t) :=
  coeff J t • direct (direct (core F) (reserve F)) ((copies _ (count J t)).comp (dephase I))

theorem degree_pos (J : Type*) [Fintype J] (t : ℕ) : 0 < degree J t := by
  unfold degree count
  omega

theorem coeff_pos (J : Type*) [Fintype J] (t : ℕ) : 0 < coeff J t :=
  inv_pos.mpr (Nat.cast_pos.mpr (degree_pos J t))

theorem channel : Channel (make F t) := by
  refine ⟨(direct_cp (direct_cp (core_cp F) (reserve_cp F))
    ((copies_cp _).comp dephase_cp)).smul (coeff_pos J t).le,?_⟩
  intro X
  have hd : (degree J t : ℂ) ≠ 0 := (Nat.cast_ne_zero.mpr (degree_pos J t).ne')
  rw [make,LinearMap.smul_apply,Matrix.trace_smul,direct_trace,direct_trace,core_trace,
    LinearMap.comp_apply,copies_trace,dephase_trace,← add_mul,← Nat.cast_add]
  exact inv_mul_cancel_left₀ hd _

variable [Fintype β]

theorem make_rank (X : Double I β) :
    (amp β (make F t) X).rank =
      (amp β (core F) X).rank + (amp β (reserve F) X).rank + count J t * (diag X).rank := by
  rw [make,amp_smul,rank_scale (coeff_pos J t).ne',direct_rank,direct_rank,amp_comp,copies_rank]
  rfl

theorem make_lower (X : Double I β) :
    (F.amp (up X)).rank + (F.amp (down X)).rank + (t+1)*(diag X).rank ≤
      (amp β (make F t) X).rank := by
  rw [make_rank,count,add_mul (Fintype.card (J × J))]
  have h := core_lower F X
  omega

theorem make_off (Y Z : Mat (I × β)) :
    (amp β (make F t) (off Y Z)).rank = (F.amp Y).rank + (F.amp Z).rank := by
  rw [make_rank,core_off,off_rank,reserve_off,diag_off,Matrix.rank_zero,mul_zero]
  omega

end
end RankChannel
