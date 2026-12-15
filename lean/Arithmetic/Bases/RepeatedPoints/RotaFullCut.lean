import Arithmetic.Bases.RepeatedPoints.RotaFullBudget

/-! Number of closed sets with bounded loss. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Girth Girth.Count
variable {β ι : Type*} [Fintype β] [Fintype ι]

lemma rk_card (M : Matroid β) (F : Set β) : rk M F ≤ Fintype.card β := by
  rw [← Nat.card_eq_fintype_card]
  apply le_trans _ (Set.ncard_le_card F)
  apply ENat.coe_le_coe.mp
  rw [rk,ENat.coe_toNat (rk_finite M F),(Set.toFinite F).cast_ncard_eq]
  exact M.eRk_le_encard _

theorem cut_bound {M : Matroid β} {T : ι → Set β} {F V : Set β} {w z n : ℕ}
    (hM : M.E = Set.univ) (hc : Fintype.card β ≤ n^2) (hn : 2 ≤ n)
    (hw : 0 < w) (hz : w ≤ z) (hf : Closed M F) (hv : V ⊆ F) (ht : ∀ i, T i ⊆ F)
    (hs : ∀ G, Closed M G → G ⊆ F → V ⊆ G → w * (rk M F - rk M G) ≤ loss T G) :
    {G | Closed M G ∧ G ⊆ F ∧ V ⊆ G ∧ loss T G ≤ z}.ncard ≤ n^(12 * (z / w)) := by
  have hz' : z ≤ w * (z/w+1) := by
    have hm := Nat.mod_lt z hw
    have hd := Nat.div_add_mod z w
    rw [mul_add,mul_one]
    omega
  have hh := count_cuts hM hf hv ht hs hw hz'
  have hb : rk M F - rk M V ≤ Fintype.card β + 1 :=
    (Nat.sub_le _ _).trans ((rk_card M F).trans (Nat.le_succ _))
  have hp : Fintype.card β + 1 ≤ n^3 := by
    have he : n^2 * 2 ≤ n^3 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hn
    have hj : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hq : 1 ≤ z / w := Nat.one_le_div_iff hw |>.mpr hz
  apply (hh.trans (budget_le hb)).trans
  apply (Nat.pow_le_pow_left hp _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem cut (β ι : Type*) [Fintype β] [Fintype ι] : CutAssertion β ι := by
  intro M T F V n w z hM _ hc hn hw _ hz hf hv ht hs
  exact (cut_bound hM hc hn hw hz hf hv ht hs).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by decide)))

end Rota.Full
