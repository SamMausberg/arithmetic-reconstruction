import Arithmetic.Rank.Rational.KneserSlice
import Arithmetic.Rank.Rational.KneserRigid

/-!
# Amount of dimension recovered

A product of two projections selects each singleton space. This gives
both a lower and an upper bound on the sum of the dimensions in an m-set.
-/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section
variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    {E A B : Finset α} {m n c : ℕ} {P : Finset α → End K W} {X : End K W}

def select (Z Y : End K W) := Z * invOn Z * Y

theorem select_fix {Y Z : End K W} (h : Y * Z = Z) : select Z Y * Z = Z := by
  rw [select,mul_assoc,h,invOn_spec]

theorem select_id {Y Z : End K W} (h : Y * Z = Z) : select Z Y * select Z Y = select Z Y := by
  have a := select_fix h
  calc
    _ = select Z Y * (Z * invOn Z * Y) := rfl
    _ = _ := by rw [←mul_assoc,←mul_assoc,a]; rfl

theorem select_rank [FiniteDimensional K W] {Y Z : End K W} (h : Y * Z = Z) :
    rk (select Z Y) = rk Z :=
  le_antisymm ((rk_mul_left _ _).trans (rk_mul_left _ _))
    ((congrArg rk (select_fix h).symm).trans_le (rk_mul_left _ _))

theorem select_zero {Y Z Y' Z' : End K W} (h : Y * Z' = 0) :
    select Z Y * select Z' Y' = 0 := by
  rw [select,select,mul_assoc,←mul_assoc Y,←mul_assoc Y,h,zero_mul,zero_mul,mul_zero]

def picked (E : Finset α) (m : ℕ) (P : Finset α → End K W) (X : End K W) (i : α) :=
  select (piece E m P X i) (atom E m P i)

namespace Slice
variable (T : Slice E m n P X)
include T

theorem pair (i : α) (hi : i ∈ E) :
    ∃ A B, Good E m A ∧ Good E m B ∧ A ∩ B = {i} ∧ atom E m P i = P A * P B := by
  have h : ∃ R, ∃ C D, Good E m C ∧ Good E m D ∧ C ∩ D = {i} ∧ P C*P D=R := by
    obtain ⟨A,ha,hi'⟩ := superset (singleton_subset_iff.mpr hi)
      (m:=m) (by rw [card_singleton];exact T.pos) (by have := T.bal.space; omega)
    obtain ⟨B,hb,he,_⟩ := bridge hi' hi' ha T.bal.space (by simp [ha.2])
    exact ⟨_,A,B,ha,hb,he,rfl⟩
  rw [atom,value,dif_pos h]
  obtain ⟨C,D,hc,hd,he,hf⟩ := Classical.choose_spec h
  exact ⟨C,D,hc,hd,he,hf.symm⟩

theorem pair_fix {i : α} (ha : Good E m A) (hb : Good E m B)
    (he : A ∩ B = {i}) : P A * P B * piece E m P X i = piece E m P X i := by
  obtain ⟨hi,hj⟩ := mem_inter.mp (show i ∈ A ∩ B by rw [he];simp)
  rw [mul_assoc,T.fixes hb hj,T.fixes ha hi]

theorem pair_zero {i j : α} (ha : Good E m A) (hb : Good E m B)
    (he : A ∩ B = {i}) (hj : j ∈ E) (hne : i ≠ j) : P A * P B * piece E m P X j = 0 := by
  rw [mul_assoc]
  by_cases h : j ∈ B
  · have hn : j ∉ A := by
      intro hi
      apply hne
      exact (mem_singleton.mp (he ▸ mem_inter.mpr ⟨hi,h⟩ : j ∈ ({i} : Finset α))).symm
    rw [T.fixes hb h,T.kills ha hj hn]
  rw [T.kills hb hj h,mul_zero]

theorem acts {i : α} (hi : i ∈ E) :
    atom E m P i * piece E m P X i = piece E m P X i := by
  obtain ⟨A,B,ha,hb,he,hf⟩ := T.pair i hi
  rw [hf]
  exact T.pair_fix ha hb he

theorem picks : Orth E (picked E m P X) where
  id i hi := select_id (T.acts hi)
  zero i hi j hj he := by
    obtain ⟨A,B,ha,hb,h₁,h₂⟩ := T.pair i hi
    apply select_zero
    rw [h₂]
    exact T.pair_zero ha hb h₁ hj he

variable [FiniteDimensional K W]

theorem mass (ha : Good E m A) (hx : Near X 1 c) :
    (∑ i ∈ A,rk (piece E m P X i)) ≤ n ∧ n ≤ (∑ i ∈ A,rk (piece E m P X i))+c := by
  constructor
  · let S := ∑ i ∈ A,picked E m P X i
    have hf : P A * S = S := by
      unfold S
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [picked,select,←mul_assoc,←mul_assoc,T.fixes ha hi]
    have hu := rk_mul_left (P A) S
    rw [hf,T.F.2.1 _ ha] at hu
    unfold S at hu
    rw [(T.picks.sum_rank ha.1).2] at hu
    exact (sum_congr rfl fun i hi => (select_rank (T.acts (ha.1 hi))).symm).trans_le hu
  have h := (hx.symm.left (P A)).rank
  rw [mul_one,T.F.2.1 _ ha,T.split ha] at h
  exact h.trans (Nat.add_le_add_right (rk_sum _ _) _)

theorem compare {i j : α} (hi : i ∈ E) (hj : j ∈ E) (hx : Near X 1 c) :
    rk (piece E m P X i) ≤ rk (piece E m P X j) + c := by
  have h₀ := T.pos
  have h₁ := T.bal.space
  have h₂ : m-1 + ({i,j} : Finset α).card ≤ E.card := by
    have hh := card_insert_le i ({j} : Finset α)
    rw [card_singleton] at hh
    omega
  obtain ⟨A,ha,_,hd⟩ := avoid (E:=E) (R:=∅) (empty_subset _) (by simp) (by simp) h₂
  have hh (x : α) (hx' : x ∈ E) (hn : x ∉ A) := T.mass
    (show Good E m (insert x A) from
      ⟨insert_subset hx' ha.1,by rw [card_insert_of_notMem hn,ha.2];omega⟩) hx
  have hA : i ∉ A := fun h => disjoint_left.mp hd h (by simp)
  have hB : j ∉ A := fun h => disjoint_left.mp hd h (by simp)
  have hi' := (hh i hi hA).1
  have hj' := (hh j hj hB).2
  rw [sum_insert hA] at hi'
  rw [sum_insert hB] at hj'
  omega

theorem lower {i : α} (hi : i ∈ E) (hx : Near X 1 c) {b : ℕ} (hn : n = m*b) :
    b - 2*c ≤ rk (piece E m P X i) := by
  have h₀ := T.pos
  obtain ⟨A,h₁,h₂⟩ := le_card_iff_exists_subset_card.mp
    (show m ≤ E.card by have := T.bal.space;omega)
  have hh := (T.mass (A:=A) ⟨h₁,h₂⟩ hx).2
  have h₃ := sum_le_sum (s:=A) (fun j hj => T.compare (h₁ hj) hi hx)
  rw [sum_const,smul_eq_mul,h₂] at h₃
  have h₄ : c ≤ m*c := Nat.le_mul_of_pos_left _ h₀
  have h₅ : b ≤ (rk (piece E m P X i) + c) + c := by
    apply Nat.le_of_mul_le_mul_left _ h₀
    rw [←hn,mul_add m _ c]
    exact hh.trans (Nat.add_le_add h₃ h₄)
  omega

end Slice
end
end RankGap.Kneser
