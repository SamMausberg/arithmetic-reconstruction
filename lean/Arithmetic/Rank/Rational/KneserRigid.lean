import Arithmetic.Rank.Rational.KneserAtoms

/-! The coordinate spaces all have the same size, and exhaust the ambient space. -/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section

variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    {E A B C D S : Finset α} {m n : ℕ} {P : Finset α → End K W}

structure Orth (E : Finset α) (p : α → End K W) : Prop where
  id : ∀ i ∈ E, p i * p i = p i
  zero : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → p i * p j = 0

namespace Orth
variable {p : α → End K W} (o : Orth E p)
include o

omit [DecidableEq α] in
theorem sums_zero (ha : A ⊆ E) (hb : B ⊆ E) (h : Disjoint A B) :
    (∑ i ∈ A, p i)*(∑ i ∈ B, p i)=0 := by
  rw [sum_mul]
  apply sum_eq_zero
  intro i hi
  rw [mul_sum]
  exact sum_eq_zero fun j hj => o.zero _ (ha hi) _ (hb hj)
    (by rintro rfl; exact disjoint_left.mp h hi hj)

variable [FiniteDimensional K W]

theorem sum_rank (ha : A ⊆ E) :
    (∑ i ∈ A, p i)*(∑ i ∈ A, p i) = ∑ i ∈ A, p i ∧
    rk (∑ i ∈ A,p i) = ∑ i ∈ A,rk (p i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hh := (subset_insert i A).trans ha
    have hs : {i} ⊆ E := singleton_subset_iff.mpr (ha (mem_insert_self _ _))
    have hdis : Disjoint {i} A := disjoint_singleton_left.mpr hi
    have h₁ := o.sums_zero hs hh hdis
    have h₂ := o.sums_zero hh hs hdis.symm
    rw [sum_singleton] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := ih hh
    have h₅ := o.id i (singleton_subset_iff.mp hs)
    rw [sum_insert hi, sum_insert hi, rk_orth_add h₅ h₃ h₁ h₂,h₄]
    rw [add_mul,mul_add,mul_add,h₁,h₂,h₅,h₃,add_zero,zero_add]
    exact ⟨rfl,rfl⟩

theorem sum_const (ha : A ⊆ E) {d : ℕ} (hr : ∀ i ∈ E, rk (p i) = d) :
    rk (∑ i ∈ A,p i) = A.card*d := by
  rw [(o.sum_rank ha).2]
  exact (sum_congr rfl (fun i hi => hr i (ha hi))).trans (by simp)

end Orth

namespace Tight
variable [FiniteDimensional K W] (T : Tight E m n P)
include T

theorem atom_act {i : α} (hi : i ∈ E) (ha : Good E m A) :
    (i ∈ A → P A * atom E m P i = atom E m P i ∧ atom E m P i * P A = atom E m P i) ∧
    (i ∉ A → P A * atom E m P i = 0 ∧ atom E m P i * P A = 0) := by
  constructor
  · exact fun h => T.fixed ha (singleton_subset_iff.mpr h)
  intro h
  obtain ⟨B,hb,he,hd⟩ := avoid (singleton_subset_iff.mpr hi)
    (m:=m) (by rw [card_singleton]; exact T.pos)
    (disjoint_singleton_left.mpr h) (by rw [ha.2]; have := T.space; omega)
  obtain ⟨h₁,h₂⟩ := T.fixed hb he
  unfold atom
  constructor
  · rw [← h₁,← mul_assoc,T.F.2.2 A B ha hb hd.symm,zero_mul]
  · rw [← h₂,mul_assoc,T.F.2.2 B A hb ha hd,mul_zero]

theorem orth : Orth E (atom E m P) := by
  constructor
  · intro i hi
    obtain ⟨A,B,ha,hb,he⟩ := T.pair_exists (singleton_subset_iff.mpr hi)
      (by rw [card_singleton]; exact T.pos)
    have hx := mem_inter.mp (show i ∈ A ∩ B by rw [he]; simp)
    have h₁ := ((T.atom_act hi ha).1 hx.1).1
    have h₂ := ((T.atom_act hi hb).1 hx.2).1
    calc
      _ = (P A * P B) * atom E m P i :=
        congrArg (· * atom E m P i) (T.value_eq ha hb he)
      _ = _ := by rw [mul_assoc,h₂,h₁]
  · intro i hi j hj hij
    obtain ⟨A,ha,he,hd⟩ := avoid (singleton_subset_iff.mpr hi)
      (m:=m) (D:={j}) (by rw [card_singleton]; exact T.pos)
      (by simp [Ne.symm hij]) (by rw [card_singleton]; have := T.space; have := T.pos; omega)
    have h₁ := ((T.atom_act hi ha).1 (singleton_subset_iff.mp he)).2
    have h₂ := ((T.atom_act hj ha).2 (disjoint_singleton_right.mp hd)).1
    rw [← h₁,mul_assoc,h₂,mul_zero]

theorem rk_pair {i j : α} (hi : i ∈ E) (hj : j ∈ E) :
    rk (atom E m P i) = rk (atom E m P j) := by
  have h₀ := T.pos
  have h₁ := T.space
  have h₂ : m-1 + ({i,j} : Finset α).card ≤ E.card := by
    have hh := card_insert_le i ({j} : Finset α)
    rw [card_singleton] at hh
    omega
  obtain ⟨A,ha,_,hd⟩ := avoid (E:=E) (R:=∅) (empty_subset _) (by simp) (by simp) h₂
  have hA : i ∉ A := fun h => disjoint_left.mp hd h (by simp)
  have hB : j ∉ A := fun h => disjoint_left.mp hd h (by simp)
  have hh (x : α) (hx : x ∈ E) (hn : x ∉ A) :
      rk (atom E m P x) + ∑ y ∈ A, rk (atom E m P y) = n := by
    have hg : Good E m (insert x A) :=
      ⟨insert_subset hx ha.1,by rw [card_insert_of_notMem hn,ha.2];omega⟩
    have hr := T.F.2.1 _ hg
    rwa [T.split hg,(T.orth.sum_rank hg.1).2,sum_insert hn] at hr
  exact Nat.add_right_cancel ((hh i hi hA).trans (hh j hj hB).symm)

theorem rigid :
    ∃ d : ℕ, n = m*d ∧ finrank K W = E.card*d ∧
      (∀ i ∈ E, rk (atom E m P i) = d) ∧ (∑ i ∈ E,atom E m P i) = 1 := by
  have h := T.space
  have hm := T.pos
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < E.card by omega)
  let d := rk (atom E m P i)
  have hh : ∀ j ∈ E, rk (atom E m P j) = d := fun j hj => T.rk_pair hj hi
  obtain ⟨A,ha,hc⟩ := le_card_iff_exists_subset_card.mp (show m ≤ E.card by omega)
  have hg : Good E m A := ⟨ha,hc⟩
  have hn : n = m*d := by
    rw [← T.F.2.1 _ hg,T.split hg,T.orth.sum_const ha hh,hc]
  have hd : finrank K W = E.card*d := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [← T.dim,hn]
    ring
  refine ⟨d,hn,hd,hh,?_⟩
  have he := rk_complement (T.orth.sum_rank (Subset.refl E)).1
  rw [T.orth.sum_const (Subset.refl E) hh,←hd] at he
  have hz : rk (1 - ∑ i ∈ E,atom E m P i) = 0 := by omega
  exact (sub_eq_zero.mp (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))).symm

end Tight
end
end RankGap.Kneser
