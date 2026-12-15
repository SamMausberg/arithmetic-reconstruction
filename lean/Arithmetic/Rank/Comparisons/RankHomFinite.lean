import Arithmetic.Rank.Fields.RankIneqComplete
import Arithmetic.Rank.Operators.RankRatioTensor

/-! The characteristic-zero failure case requires finite exceptional
prime sets. A single nonzero arrow realizes each such set. -/
namespace RankHom.Finite
open Module LinearMap
open scoped Kronecker Matrix
variable {K : Type*} [Field K] {D : Type} [Fintype D]

def single (A : Matrix D D K) : Fin 3 → Matrix D D K :=
  fun t => if t = 0 then A else 0

omit [Fintype D] in
theorem pencil_single (A : Matrix D D K) {n : ℕ} (T : Fin 3 → Matrix (Fin n) (Fin n) K) :
    pencil (single A) T = A ⊗ₖ T 0 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  have hs (t : Fin 3) : single A t i j = if t=0 then A i j else 0 := by
    unfold single; split_ifs <;> rfl
  simp [pencil,hs,Matrix.kroneckerMap_apply]

theorem order (A B : Matrix D D K) : Order (single A) (single B) ↔ B.rank ≤ A.rank := by
  rw [order_iff,square_tests]
  simp only [pencil_single,RankRatio.kron_rank]
  constructor
  · intro h
    simpa [Matrix.rank_one] using h 1 (fun _ => 1)
  · exact fun h _ _ => Nat.mul_le_mul_right _ h

variable (K : Type*) [Field K] (m : ℕ)

def partialId : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  Matrix.diagonal fun i => if i = 0 then 0 else 1

def off : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  Matrix.of (fun _ _ => (1:K)) - 1

theorem partial_rank : (partialId K m).rank = m := by
  classical
  rw [partialId,Matrix.rank_diagonal]
  let p := fun i : Fin (m+1) => (if i = 0 then (0:K) else 1) ≠ 0
  have e : {i // p i} ≃ {i : Fin (m+1) // ¬ i = 0} :=
    Equiv.subtypeEquivRight fun i => by simp [p]
  rw [Fintype.card_congr e,Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
  omega

theorem off_apply (v : Fin (m+1) → K) (i : Fin (m+1)) :
    (off K m).mulVecLin v i = (∑ j, v j) - v i := by
  rw [Matrix.mulVecLin_apply,off,Matrix.sub_mulVec,Matrix.one_mulVec]
  simp [Matrix.mulVec,dotProduct]

theorem off_rank : (off K m).rank ≤ m ↔ (m:K) = 0 := by
  have hd := (off K m).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  rw [Matrix.rank,show (finrank K (range (off K m).mulVecLin) ≤ m) ↔
      finrank K (ker (off K m).mulVecLin) ≠ 0 from by omega,
    ne_eq,Submodule.finrank_eq_zero,ker_eq_bot']
  constructor
  · intro h
    by_contra hn
    apply h
    intro v hv
    let t := ∑ j, v j
    have hc (i) : t = v i := by
      have hi := congrFun hv i
      rw [off_apply,Pi.zero_apply,sub_eq_zero] at hi
      exact hi
    have hz : t = 0 := by
      apply (mul_eq_zero.mp (show (m:K)*t = 0 from ?_)).resolve_left hn
      have he : ((m:K)+1)*t = t := by
        calc
          _ = ∑ _ : Fin (m+1), t := by simp
          _ = t := Finset.sum_congr rfl (fun i _ => hc i)
      rw [add_mul,one_mul,add_eq_right] at he
      exact he
    exact funext fun i => (hc i).symm.trans hz
  · intro hm hk
    have he := hk (fun _ => 1) (by ext i; simp [off_apply,hm])
    exact one_ne_zero (congrFun he 0)

end RankHom.Finite
