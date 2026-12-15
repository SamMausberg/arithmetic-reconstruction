import Arithmetic.Bases.Types.RotaDensePieces
import Arithmetic.Bases.Types.RotaDenseSort

/-! # The deterministic protected block by stable sorting -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

abbrev Copies (k b : ℕ) := Fin (2*b) × Fin (k^4) × Bool × Pair k

lemma enough_room {n k h b N : ℕ} (p : Size n k h) (hb : k^12*b ≤ 3*N) :
    Fintype.card (Copies k b) ≤ blocks N k := by
  simp only [Copies,Pair,Packet,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have h1 : 7680*k^9 ≤ k^12 := by
    calc 7680*k^9
      _ ≤ k^3*k^9 := Nat.mul_le_mul_right _
        ((by decide : 7680 ≤ (100:ℕ)^3).trans (Nat.pow_le_pow_left p.large _))
      _ = _ := by ring
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) p.pos)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  exact le_trans (le_of_eq (by ring : 3*(2*b*(k^4*(2*(8*k^2*(8*k^2))))*(10*k)) =
    7680*k^9*b)) ((Nat.mul_le_mul_right _ h1).trans hb)

theorem guard (α κ τ : Type*) [DecidableEq α] [Fintype κ] [DecidableEq κ] :
    GuardAssertion α κ τ := by
  intro R c a n k h N b M P D p hsize _ _ hb hm ha hw
  obtain ⟨S,hs,hsep⟩ := masks (hm.le.trans hsize)
  choose V hv hq using fun i ↦ sides (R := R) p hm (hs i) ha hw
  let U (e : Copies k b) := V e.2.1 e.2.2
  have hu : Balanced c a M U :=
    ⟨fun e ↦ (hv e.2.1).1 e.2.2,fun e ↦ (hv e.2.1).2 e.2.2⟩
  have hx : ∃ X, X ⊆ M ∧ Quota c a X := by
    obtain ⟨X,_,_,hX,hQ⟩ := fill_marked p ha (empty_subset M)
      (disjoint_empty_right _) (by simp) (by simp) hw
    exact ⟨X,hX,hQ⟩
  obtain ⟨W,hW,hj⟩ := pad U hu hx (enough_room p hb)
  refine ⟨W,hW,?_⟩
  intro z
  have he := sort_bound (P z).bound (D z).sub (D z).base hs hsep
  have ht := sum_le_sum (s := univ) (fun i _ ↦ hq i (P z) (D z))
  have hh : b*(D z).t ≤ ∑ e, (D z).slack (U e) := by
    rw [Fintype.sum_prod_type]
    dsimp only [U]
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have he' := he.trans (Nat.mul_le_mul_left 2 ht)
    rw [mul_comm 2 b,mul_assoc]
    refine (Nat.mul_le_mul_left b he').trans_eq ?_
    rw [Fintype.sum_prod_type]
  have hc := hh.trans (hj (D z).slack)
  refine (Nat.add_le_add_left hc _).trans_eq ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun _ _ ↦ (D z).pay _)

end Rota.Dense
