import Arithmetic.Bases.Packing.RotaEnergyDef
import Mathlib.Algebra.Order.Chebyshev

/-!
# Counting palette incidences

A nearly full rectangular block leaves few incidences across the cut.
Every colour has high total codegree with the palette around most of its
incidences within the block, by a local Cauchy inequality.
-/
noncomputable section
open scoped Classical
namespace Rota.Energy
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : ι → Finset ι} {r : ℕ} {I J : Finset ι}

def incidences (P : ι → Finset ι) (I J : Finset ι) :=
  ∑ j ∈ J, #(P j ∩ I)

lemma by_rows (P : ι → Finset ι) (I J : Finset ι) :
    incidences P I J = ∑ x ∈ I, #(cols P x ∩ J) := by
  have he (j : ι) : P j ∩ I = I.filter (fun x ↦ x ∈ P j) := by ext; simp [and_comm]
  have hf (x : ι) : cols P x ∩ J = J.filter (fun j ↦ x ∈ P j) := by
    ext; simp [cols,and_comm]
  unfold incidences
  simp_rw [he,hf,card_filter]
  rw [sum_comm]

lemma on_compl (A B : Finset ι) : A ∩ Bᶜ = A \ B := by ext; simp

lemma both (P : ι → Finset ι) (I J : Finset ι) :
    incidences P I J + incidences P I Jᶜ = ∑ x ∈ I, #(cols P x) := by
  rw [by_rows,by_rows,← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by rw [on_compl,card_inter_add_card_sdiff]

lemma Split.into (h : Split P r I J) : 100*incidences P Iᶜ J ≤ r*r := by
  have he : 200*incidences P Iᶜ J ≤ #J*r := by
    unfold incidences
    rw [mul_sum]
    simpa using sum_le_sum (s := J) fun j hj ↦ show 200*#(P j ∩ Iᶜ) ≤ r by
      rw [on_compl]
      exact h.leak j hj
  nlinarith only [he,Nat.mul_le_mul_right r h.jhi]

lemma Split.mass (h : Split P r I J) : 100*incidences P I J ≥ 198*r*r := by
  have he : #J*(199*r) ≤ 200*incidences P I J := by
    unfold incidences
    rw [mul_sum]
    simpa using sum_le_sum (s := J) fun j hj ↦ h.many j hj
  nlinarith only [he,Nat.mul_le_mul_right (199*r) h.jlo]

lemma Split.away (h : Split P r I J) : 200*incidences P I Jᶜ ≤ 3*r*r := by
  have he : #J*(199*r) ≤ 200*incidences P I J := by
    unfold incidences
    rw [mul_sum]
    simpa using sum_le_sum (s := J) fun j hj ↦ h.many j hj
  have ht : incidences P I J + incidences P I Jᶜ ≤ #I*r := by
    rw [both]
    simpa using sum_le_sum (s := I) fun x _ ↦ h.row x

  have hj : 200*#I ≤ 200*#J + r := h.diff
  nlinarith only [ht,he,Nat.mul_le_mul_right r hj,Nat.mul_le_mul_right r h.jhi]

lemma N_cols (P : ι → Finset ι) (x y : ι) :
    N P x y = (#(cols P x ∩ cols P y) : ℤ) := by
  have he : cols P x ∩ cols P y = univ.filter fun j ↦ x ∈ P j ∧ y ∈ P j := by
    ext; simp [cols]
  rw [he,card_filter]
  simp [N,bit,ite_and]
  refine sum_congr rfl fun j _ ↦ ?_
  split <;> split <;> rfl

lemma Split.low_mass (h : Split P r I J) (x : ι) {L : Finset ι}
    (hL : L ⊆ J) (hx : L ⊆ cols P x) (hl : ∀ j ∈ L, 100*u P x j < 34*(r:ℤ)^2) :
    100*#L ≤ 69*r := by
  let d (y : ι) : ℤ := #(cols P y ∩ L)
  have hn (y : ι) : d y ≤ N P x y := by
    rw [N_symm,N_cols]
    unfold d
    have hsub : cols P y ∩ L ⊆ cols P y ∩ cols P x :=
      fun _ h ↦ mem_inter.mpr ⟨(mem_inter.mp h).1,hx (mem_inter.mp h).2⟩
    exact_mod_cast card_le_card hsub
  have hd : 199*(#L:ℤ)*r ≤ 200*∑ y ∈ I, d y := by
    have hh : #L*(199*r) ≤ 200*incidences P I L := by
      unfold incidences
      rw [mul_sum]
      simpa using sum_le_sum (s := L) fun j hj ↦ h.many j (hL hj)
    rw [by_rows] at hh
    unfold d
    rw [mul_comm 199, mul_assoc]
    exact_mod_cast hh
  have he : (∑ y ∈ I, d y ^ 2) ≤ ∑ j ∈ L, u P x j := by
    calc
      _ ≤ ∑ y ∈ I, d y * N P x y := by
        refine sum_le_sum fun y _ ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hn y) (by unfold d; omega)
      _ = ∑ j ∈ L, ∑ y ∈ P j ∩ I, N P x y := by
        have eq (y : ι) : d y * N P x y = ∑ j ∈ L, if y ∈ P j then N P x y else 0 := by
          rw [← sum_filter,sum_const]
          have ef : L.filter (fun j ↦ y ∈ P j) = cols P y ∩ L := by ext; simp [cols,and_comm]
          rw [ef,nsmul_eq_mul]
        simp_rw [eq]
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_filter]
        congr 1
        ext; simp [and_comm]
      _ ≤ _ := sum_le_sum fun j _ ↦
        sum_le_sum_of_subset_of_nonneg inter_subset_left fun y _ _ ↦ N_nonneg _ _ _
  have hu : 100*(∑ y ∈ I, d y^2) ≤ (#L:ℤ)*(34*(r:ℤ)^2) := by
    refine (mul_le_mul_of_nonneg_left he (by decide : (0:ℤ) ≤ 100)).trans ?_
    rw [mul_sum]
    simpa using sum_le_sum (s := L) (fun j hj ↦ (hl j hj).le)
  have hc := sq_sum_le_card_mul_sum_sq (s := I) (f := d)
  have hp : 0 ≤ 199*(#L:ℤ)*r := mul_nonneg (by omega) (by omega)
  have hi : (#I:ℤ) ≤ 2*r := by exact_mod_cast h.ihi
  have hb := mul_self_le_mul_self hp hd
  have ho := mul_le_mul_of_nonneg_right hi
    (show (0:ℤ) ≤ ∑ y ∈ I, d y ^ 2 by exact sum_nonneg fun _ _ ↦ sq_nonneg _)
  have he' := mul_le_mul_of_nonneg_left hu (show (0:ℤ) ≤ r by omega)
  by_cases hl0 : #L = 0
  · omega
  have hr := h.large
  have hp' : 0 < (#L:ℤ) * r^2 := by
    exact mul_pos (by omega) (pow_pos (by omega) _)
  have hf : 100*(#L:ℤ)*((#L:ℤ)*r^2) ≤ 69*r*((#L:ℤ)*r^2) := by
    nlinarith only [hb,hc,ho,he',mul_nonneg (show (0:ℤ) ≤ r by omega) hp'.le]
  have := le_of_mul_le_mul_right hf hp'
  omega

end Rota.Energy
