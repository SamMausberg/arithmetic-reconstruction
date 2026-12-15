import Arithmetic.Bases.FinalRow.RotaSevenRay
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A pair of labels live at the same coordinate can differ in normalized
form at just one other position. The calculation includes characteristic two. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

namespace Ray
variable {v w : Ray K} {i j k l : Idx}

def Same (v w : Ray K) (i j : Idx) : Prop :=
  v.x j * w.x i = w.x j * v.x i ∧ v.u j * w.u i = w.u j * v.u i

lemma same_norm {a b : Idx} (ha : v.live a) (hb : w.live b) :
    (v.norm a).Same (w.norm b) i j ↔ v.Same w i j := by
  unfold Same
  simp only [norm]
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    mul_comm (w.x b) (v.x a),mul_comm (w.u b) (v.u a),
    div_left_inj' (mul_ne_zero ha.1 hb.1),div_left_inj' (mul_ne_zero ha.2 hb.2)]

structure Separated (v w : Ray K) : Prop where
  self : v.total v ≠ 0
  other : w.total w ≠ 0
  off : v.total w = 0
  rev : w.total v = 0
  local_zero : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → v.live i → w.live i →
    ¬ v.Same w i j → v.tri w i j k = 0 ∧ w.tri v i j k = 0

lemma Separated.symm (h : Separated v w) : Separated w v := by
  refine ⟨h.other,h.self,h.rev,h.off,?_⟩
  intro i j k hij hik hjk hw hv hn
  exact (h.local_zero i j k hij hik hjk hv hw (fun a => hn ⟨a.1.symm,a.2.symm⟩)).symm

lemma Separated.norm (h : Separated v w) (hv : v.live i) (hw : w.live i) :
    Separated (v.norm i) (w.norm i) := by
  constructor
  · rw [norm_total]
    exact div_ne_zero h.self (mul_ne_zero hv.2 hv.1)
  · rw [norm_total]
    exact div_ne_zero h.other (mul_ne_zero hw.2 hw.1)
  · rw [norm_total,h.off,zero_div]
  · rw [norm_total,h.rev,zero_div]
  intro j k l hjk hjl hkl vj wj hn
  have hh := h.local_zero j k l hjk hjl hkl ((v.norm_live hv).mp vj)
    ((w.norm_live hw).mp wj) (fun ha => hn ((same_norm hv hw).mpr ha))
  rw [norm_tri,norm_tri,hh.1,hh.2,zero_div,zero_div]
  exact ⟨rfl,rfl⟩

lemma sum_constant (f : Idx → K) (i : Idx) (c : K) (h : ∀ k, k ≠ i → f k = c) :
    ∑ k, f k = f i + 6*c := by
  have he (k : Idx) : f k = c + if k = i then f i - c else 0 := by
    by_cases hk : k = i
    · rw [hk,if_pos rfl]; ring
    rw [if_neg hk,h _ hk,add_zero]
  calc
    _ = ∑ k, (c + if k = i then f i - c else 0) := Finset.sum_congr rfl (fun k _ => he k)
    _ = _ := by simp [Finset.sum_add_distrib,Idx]; ring

private lemma no_constant {c : K} (h : 1+c+c = 0) (g : 1+6*c = 0) : False := by
  have he : (2 : K) = 0 := by linear_combination 3*h - g
  have ht : (1 : K) = 0 := by linear_combination h - c*he
  exact one_ne_zero ht

structure Collision (v w : Ray K) (i : Idx) : Prop extends Separated v w where
  first : v.unit i
  second : w.unit i

lemma Collision.symm (h : Collision v w i) : Collision w v i :=
  ⟨h.toSeparated.symm,h.second,h.first⟩

lemma Collision.equation (h : Collision v w i) (hd : ¬v.agree w j)
    (hik : i ≠ k) (hjk : j ≠ k) : 1 + v.prod w j + v.prod w k = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    exact hd (v.unit_agree w h.first h.second)
  have hn : ¬v.Same w i j := by
    intro ha
    apply hd
    unfold Same at ha
    simpa only [h.first.1,h.second.1,h.first.2,h.second.2,mul_one] using ha
  have he := (h.local_zero i j k hij hik hjk (v.live_of_unit h.first)
    (w.live_of_unit h.second) hn).1
  rwa [tri,v.prod_one w h.first h.second] at he

lemma spare (i j k : Idx) : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  by_contra! h
  have hs : (univ : Set Idx) ⊆ {i,j,k} := by
    intro l _
    simp only [mem_insert_iff,mem_singleton_iff]
    by_cases hi : l = i
    · exact Or.inl hi
    by_cases hj : l = j
    · exact Or.inr (Or.inl hj)
    exact Or.inr (Or.inr (h l hi hj))
  have hc := (ncard_le_ncard hs).trans (ncard_insert_le _ _)
  have hd := ncard_insert_le j ({k} : Set Idx)
  simp only [ncard_univ,Idx,Nat.card_fin,ncard_singleton] at hc hd
  omega

lemma Collision.unique (h : Collision v w i) (hd : ¬v.agree w j) (hkj : k ≠ j) :
    v.agree w k := by
  by_contra hk
  have hik : i ≠ k := fun he => hk (he ▸ v.unit_agree w h.first h.second)
  have hij : i ≠ j := fun he => hd (he ▸ v.unit_agree w h.first h.second)
  obtain ⟨l,li,lj,lk⟩ := spare i j k
  have he : v.prod w j = v.prod w k :=
    add_left_cancel (add_right_cancel ((h.equation hd li.symm lj.symm).trans
      (h.equation hk li.symm lk.symm).symm))
  have hf (r : Idx) (hr : r ≠ i) : v.prod w r = v.prod w k := by
    by_cases h' : r = j
    · exact h' ▸ he
    exact add_left_cancel ((h.equation hd hr.symm (Ne.symm h')).trans
      (h.equation hd hik hkj.symm).symm)
  have e := h.equation hd hik hkj.symm
  rw [he] at e
  have g := h.off
  rw [total,sum_constant _ i _ hf,v.prod_one w h.first h.second] at g
  exact no_constant e g

end Ray
end Rota.Seven
