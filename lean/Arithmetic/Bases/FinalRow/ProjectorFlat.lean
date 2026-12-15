import Arithmetic.Bases.FinalRow.ProjectorRigidity

/-! The only solutions are inverse-orthogonal frames with vanishing
off-diagonal multipliers. In particular no solution exists when
the characteristic divides the dimension. -/
noncomputable section
namespace Rota.Projectors.System
open Finset
variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

variable (S : System J K)

def Active := ∀ b, ∃ i, S.d b i ≠ 0

lemma zero_weight (hn : 3 ≤ Fintype.card J) (h : S.Active)
    {c : J} (hc : S.w c ≠ 0) (b : J) (hbc : b ≠ c) : S.w b = 0 := by
  obtain ⟨a,hab,hac⟩ := apart hn b c
  obtain ⟨i,hi⟩ := h a
  obtain ⟨j,hji,_⟩ := apart hn i i
  rw [S.eqn b i j hji.symm,S.sparse hn hc hac hi b hab.symm hbc]
  simp

lemma central_zero (hn : 3 ≤ Fintype.card J) (h : S.Active)
    {c b i : J} (hc : S.w c ≠ 0) (hbc : b ≠ c) (hi : S.d b i ≠ 0) :
    S.u c i = 0 := by
  have hx := S.zero_weight hn h hc b hbc
  have hall : S.x b i * S.u b i = 1 := by
    have ht := S.trace b
    rw [sum_eq_single i] at ht
    · exact ht
    · intro j _ hj
      have hz := S.unique hn hc hbc hi j hj
      simpa [d,hx] using hz
    simp
  have ht : (∑ a, S.x a i * S.u a i) = S.x b i * S.u b i + S.x c i * S.u c i := by
    calc
      _ = ∑ a, ((if a = b then S.x b i * S.u b i else 0) +
          (if a = c then S.x c i * S.u c i else 0)) := by
        apply sum_congr rfl
        intro a _
        by_cases hab : a = b
        · subst a; simp [hbc]
        by_cases hac : a = c
        · subst a; simp [hbc.symm]
        simp [hab,hac,S.sparse hn hc hbc hi a hab hac]
      _ = _ := by simp [sum_add_distrib]
  rw [S.complete,if_pos rfl,hall] at ht
  exact (mul_eq_zero.mp (show S.x c i * S.u c i = 0 by linear_combination -ht)).resolve_left
    (S.x_nonzero hn hc i)

theorem not_active (hn : 3 ≤ Fintype.card J) : ¬ S.Active := by
  intro h
  obtain ⟨c,hc⟩ := S.weight_nonzero hn
  obtain ⟨k,hk⟩ := h c
  have claim (b : J) (hbc : b ≠ c) : S.d b k ≠ 0 := by
    obtain ⟨i,hi⟩ := h b
    have he : i = k := by
      by_contra hne
      exact S.u_nonzero hk hne (S.central_zero hn h hc hbc hi)
    rwa [← he]
  obtain ⟨b,hbc,_⟩ := apart hn c c
  obtain ⟨a,hab,hac⟩ := apart hn b c
  have ha := claim a hac
  have he := S.sparse hn hc hbc (claim b hbc) a hab hac
  apply ha
  rw [S.component a (show k ≠ _ from (apart hn k k).choose_spec.1.symm),he,zero_mul,mul_zero]

theorem classification (hn : 3 ≤ Fintype.card J) :
    (∀ i j, i ≠ j → S.h i j = 0) ∧
    (∀ b i, S.x b i * S.u b i = S.w b) ∧
    (∀ b, (Fintype.card J : K) * S.w b = 1) := by
  have hn' := S.not_active hn
  unfold Active at hn'
  push_neg at hn'
  obtain ⟨a,ha⟩ := hn'
  have hq (i : J) : S.x a i * S.u a i = S.w a := (sub_eq_zero.mp (ha i)).symm
  have hw : S.w a ≠ 0 := by
    intro he
    have ht := S.trace a
    simp [hq,he] at ht
  have hh (i j : J) (hij : i ≠ j) : S.h i j = 0 := by
    have hx : S.x a i ≠ 0 := left_ne_zero_of_mul ((hq i).trans_ne hw)
    have hu : S.u a j ≠ 0 := right_ne_zero_of_mul ((hq j).trans_ne hw)
    exact (mul_eq_zero.mp ((S.component a hij).symm.trans (ha i))).resolve_right (mul_ne_zero hx hu)
  have hr (b i : J) : S.x b i * S.u b i = S.w b := by
    obtain ⟨j,hj,_⟩ := apart hn i i
    rw [S.eqn b i j hj.symm,hh _ _ hj.symm,zero_mul,add_zero]
  refine ⟨hh,hr,fun b => ?_⟩
  simpa only [hr,sum_const,card_univ,nsmul_eq_mul] using S.trace b

include S in
theorem obstruction (hn : 3 ≤ Fintype.card J) (hz : (Fintype.card J : K) = 0) : False := by
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have he := (S.classification hn).2.2 b
  rw [hz,zero_mul] at he
  exact zero_ne_one he

end Rota.Projectors.System
