import Arithmetic.Rank.Rational.KneserClean
import Arithmetic.Rank.Rational.KneserAtoms

/-!
# Recovering all coordinates on the common inputs

Exchanging one element gives the difference of the two corresponding
singleton terms. The constant of summation is in two disjoint images.
This argument does not require invariance of the input space.
-/
namespace RankGap.Kneser
open Module Finset Transfer
noncomputable section

variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    {E A B C D S : Finset α} {m n : ℕ} {P : Finset α → End K W} {X : End K W}

structure Slice (E : Finset α) (m n : ℕ) (P : Finset α → End K W) (X : End K W) : Prop where
  F : Family E m n P
  pos : 0 < m
  bal : Balanced E m (fun A => P A*X) (fun A B => P A*P B*X)

def piece (E : Finset α) (m : ℕ) (P : Finset α → End K W) (X : End K W) (i : α) :=
  atom E m P i * X

namespace Slice
variable (T : Slice E m n P X)
include T

theorem piece_eq {i : α} (ha : Good E m A) (hb : Good E m B) (he : A ∩ B = {i}) :
    piece E m P X i = P A * P B * X := by
  have h : ∃ R, ∃ C D, Good E m C ∧ Good E m D ∧ C ∩ D = {i} ∧ P C*P D=R :=
    ⟨_,A,B,ha,hb,he,rfl⟩
  rw [piece,atom,value,dif_pos h]
  obtain ⟨C,D,hc,hd,he',hf⟩ := Classical.choose_spec h
  rw [←hf]
  exact T.bal.same hc hd ha hb (he'.trans he.symm)

theorem fixes (ha : Good E m A) {i : α} (h : i ∈ A) :
    P A * piece E m P X i = piece E m P X i := by
  have hs := singleton_subset_iff.mpr h
  obtain ⟨B,hb,he,_⟩ := bridge hs hs ha T.bal.space (by simp [ha.2])
  rw [T.piece_eq ha hb he,←mul_assoc,←mul_assoc,T.F.1 A ha]

theorem kills (ha : Good E m A) {i : α} (hi : i ∈ E) (h : i ∉ A) :
    P A * piece E m P X i = 0 := by
  obtain ⟨B,hb,he,hd⟩ := avoid (singleton_subset_iff.mpr hi)
    (m:=m) (by rw [card_singleton]; exact T.pos) (disjoint_singleton_left.mpr h)
    (by rw [ha.2]; have := T.bal.space; omega)
  rw [←T.fixes hb (singleton_subset_iff.mp he),←mul_assoc,T.F.2.2 _ _ ha hb hd.symm,zero_mul]

theorem drop (ha : Good E m A) (hb : Good E m B) (he : (A ∪ B).card ≤ m+1) :
    P A * X - (∑ i ∈ A, piece E m P X i) =
      P A * P B * X - (∑ i ∈ A ∩ B, piece E m P X i) := by
  have hc := card_union_add_card_inter A B
  have hh := card_sdiff_add_card_inter A B
  rw [ha.2,hb.2] at hc
  rw [ha.2] at hh
  have hs : (A \ B).card ≤ 1 := by omega
  have h₀ := sum_sdiff (f:=piece E m P X) (show A ∩ B ⊆ A from inter_subset_left)
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at h₀
  have h₁ : P A * P B * X + ∑ i ∈ A \ B, piece E m P X i = P A * X := by
    rcases Nat.eq_zero_or_pos (A \ B).card with h|h
    · have h' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
      have he' : A = B := eq_of_subset_of_card_le h' (hb.2.trans ha.2.symm).le
      rw [card_eq_zero.mp h,sum_empty,add_zero,←he',T.F.1 _ ha]
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (A \ B).card=1 by omega)
    have hi' := mem_sdiff.mp (show i ∈ A \ B by rw [hi];simp)
    obtain ⟨D,hd,hD,hd'⟩ := avoid (singleton_subset_iff.mpr (ha.1 hi'.1))
      (m:=m) (by rw [card_singleton]; exact T.pos) (disjoint_singleton_left.mpr hi'.2)
      (by rw [hb.2]; have := T.bal.space; omega)
    have hcut : A ∩ D = {i} := by
      refine Subset.antisymm ?_ (subset_inter (singleton_subset_iff.mpr hi'.1) hD)
      intro x hx
      rw [←hi]
      have hAD := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hAD.1,disjoint_left.mp hd' hAD.2⟩
    have hsub : A ⊆ B ∪ D := by
      intro x hx
      by_cases hxb : x ∈ B
      · exact mem_union_left _ hxb
      have hm : x ∈ A \ B := mem_sdiff.mpr ⟨hx,hxb⟩
      rw [hi] at hm
      exact mem_union_right _ (hD hm)
    rw [hi,sum_singleton,T.piece_eq ha hd hcut]
    exact T.bal.right hb hd ha hd'.symm hsub
  rw [←h₀,←h₁]
  abel

theorem constant (ha : Good E m A) (hb : Good E m B) :
    P A * X - (∑ i ∈ A, piece E m P X i) =
      P B * X - (∑ i ∈ B, piece E m P X i) := by
  apply connected (R:=∅) (f:=fun C => P C*X-∑ i ∈ C,piece E m P X i) ha hb
    (empty_subset _) (empty_subset _)
  intro C D hc hd _ _ he
  rw [T.drop hc hd he,T.drop hd hc (by rwa [union_comm]),inter_comm C D,
    show P C*P D*X=P D*P C*X from T.bal.comm hc hd]

theorem split (ha : Good E m A) : P A * X = ∑ i ∈ A, piece E m P X i := by
  obtain ⟨B,hb,_,hd⟩ := avoid (R:=∅) (D:=A) (E:=E) (m:=m) (empty_subset _)
    (by simp) (by simp) (by rw [ha.2]; have := T.bal.space; omega)
  have h := congrArg (P A * ·) (T.constant ha hb)
  dsimp only at h
  rw [mul_sub,←mul_assoc,T.F.1 A ha,mul_sum,
     sum_congr rfl (fun i hi => T.fixes ha (i:=i) hi),mul_sub,←mul_assoc,
     T.F.2.2 _ _ ha hb hd.symm,zero_mul,mul_sum,
     sum_eq_zero (fun i hi => T.kills ha (hb.1 hi) (disjoint_left.mp hd hi)),sub_zero] at h
  exact sub_eq_zero.mp h

end Slice
end
end RankGap.Kneser
