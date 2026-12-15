import Arithmetic.Bases.Types.RotaSageGreedy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist

/-!
# Separating masks pay for the projected excess rank

Run the same stable binary radix sort on two orders of the template,
one beginning with a projected basis and one ending with it. The final
orders agree. Initially the total greedy marginal of the complementary
labels differs by their entire rank. Each stable partition changes this
statistic by at most the connectivity of the mask.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

theorem masks {α : Type*} {M : Finset α} {L : ℕ} (h : M.card ≤ 2^L) :
    ∃ S : Fin L → Finset α, (∀ i, S i ⊆ M) ∧
      ∀ x ∈ M, ∀ y ∈ M, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y := by
  have hc : Fintype.card ↥M ≤ Fintype.card (Fin L → Bool) := by
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let S (i : Fin L) := M.filter (fun x ↦ ∃ hx : x ∈ M, e ⟨x,hx⟩ i = true)
  have he (x) (hx : x ∈ M) (i) : x ∈ S i ↔ e ⟨x,hx⟩ i = true := by
    simp [S,hx]
  refine ⟨S,fun _ ↦ filter_subset _ _,?_⟩
  intro x hx y hy hxy
  have hh : e ⟨x,hx⟩ = e ⟨y,hy⟩ := by
    funext i
    exact Bool.eq_iff_iff.mpr ((he x hx i).symm.trans ((hxy i).trans (he y hy i)))
  exact congrArg Subtype.val (e.injective hh)

namespace Stable
variable {α : Type*} [DecidableEq α] {L : ℕ} {S : Fin L → Finset α}
    {M D E : Finset α} {l m : List α}

def radix : {L : ℕ} → (Fin L → Finset α) → List α → List α
  | 0, _, l => l
  | _+1, S, l => pass (S 0) (radix (fun i ↦ S i.succ) l)

lemma radix_set (S : Fin L → Finset α) (l : List α) : (radix S l).toFinset = l.toFinset := by
  induction L with
  | zero => rfl
  | succ L ih => rw [radix,pass_set,ih]

lemma radix_filter (p : α → Bool) (S : Fin L → Finset α) (l : List α) :
    (radix S l).filter p = radix S (l.filter p) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [radix,radix,pass,pass,List.filter_append]
    unfold front back
    rw [List.filter_comm p,List.filter_comm p,ih]

lemma radix_eq (S : Fin L → Finset α) (hl : l.toFinset = M) (hm : m.toFinset = M)
    (hnl : l.Nodup) (hnm : m.Nodup)
    (hsep : ∀ x ∈ M, ∀ y ∈ M, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y) :
    radix S l = radix S m := by
  induction L generalizing l m M with
  | zero =>
    have hsize : M.card ≤ 1 := card_le_one.mpr
      (fun x hx y hy ↦ hsep x hx y hy (fun i ↦ Fin.elim0 i))
    have hsl : l.length = M.card := (List.toFinset_card_of_nodup hnl).symm.trans (congrArg card hl)
    have hsm : m.length = M.card := (List.toFinset_card_of_nodup hnm).symm.trans (congrArg card hm)
    by_cases h : M.card = 0
    · rw [List.eq_nil_of_length_eq_zero (hsl.trans h),List.eq_nil_of_length_eq_zero (hsm.trans h)]
    · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show m.length = 1 by omega)
      have he := hl.trans hm.symm
      change ({x} : Finset α) = {y} at he
      rw [singleton_inj] at he
      rw [he]
  | succ L ih =>
    rw [radix,radix,pass,pass]
    unfold front back
    rw [radix_filter,radix_filter,radix_filter,radix_filter]
    congr 1
    · apply ih (M := M ∩ S 0) _ (by change (front _ _).toFinset = _; rw [front_set,hl])
        (by change (front _ _).toFinset = _; rw [front_set,hm]) (hnl.filter _) (hnm.filter _)
      intro x hx y hy he
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      exact hsep x hx y hy (Fin.cases (by simp [hx',hy']) he)
    · apply ih (M := M \ S 0) _ (by change (back _ _).toFinset = _; rw [back_set,hl])
        (by change (back _ _).toFinset = _; rw [back_set,hm]) (hnl.filter _) (hnm.filter _)
      intro x hx y hy he
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact hsep x hx y hy (Fin.cases (by simp [hx',hy']) he)

lemma radix_cost (R : Rank α) (hE : E ⊆ M) (hl : l.toFinset = M) (hs : ∀ i, S i ⊆ M) :
    Nat.dist (gain R E ∅ l) (gain R E ∅ (radix S l)) ≤
      ∑ i, (R (S i) + R (M \ S i) - R M) := by
  induction L with
  | zero => simp [radix]
  | succ L ih =>
    let T (i : Fin L) := S i.succ
    have h0 := ih (S := T) (fun i ↦ hs i.succ)
    have htl := (radix_set T l).trans hl
    have h1 := gain_pass_le R E htl (hs 0)
    have h2 := gain_pass_ge R hE htl (hs 0)
    have h3 : Nat.dist (gain R E ∅ (radix T l)) (gain R E ∅ (pass (S 0) (radix T l))) ≤
        R (S 0) + R (M \ S 0) - R M := by
      unfold Nat.dist
      omega
    rw [radix,Fin.sum_univ_succ,add_comm (R (S 0) + R (M \ S 0) - R M)]
    exact (Nat.dist.triangle_inequality _ _ _).trans (Nat.add_le_add h0 h3)

end Stable

open Stable in
theorem sort_bound {α : Type*} [DecidableEq α] {R : Rank α} {n L : ℕ}
    {M D : Finset α} {S : Fin L → Finset α}
    (hr : Bound R n) (hd : D ⊆ M) (base : Basis R n D) (hs : ∀ i, S i ⊆ M)
    (hsep : ∀ x ∈ M, ∀ y ∈ M, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y) :
    R (M \ D) ≤ 2 * ∑ i, (R (S i) + R (M \ S i) - n) := by
  let E := M \ D
  let l := E.toList ++ D.toList
  let m := D.toList ++ E.toList
  have hdj : Disjoint E D := disjoint_left.mpr fun _ h hx ↦ (mem_sdiff.mp h).2 hx
  have hM : R M = n := (hr.top _).antisymm (base.rank.ge.trans (R.mono hd))
  have hl : l.toFinset = M := by
    rw [show l = _ from rfl,List.toFinset_append,toList_toFinset,toList_toFinset,
      sdiff_union_of_subset hd]
  have hm : m.toFinset = M := by
    rw [show m = _ from rfl,List.toFinset_append,toList_toFinset,toList_toFinset,
      union_sdiff_of_subset hd]
  have hnl : l.Nodup := List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,
    fun x hx y hy he ↦ disjoint_left.mp hdj (mem_toList.mp hx) (he.symm ▸ mem_toList.mp hy)⟩
  have hnm : m.Nodup := List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,
    fun x hx y hy he ↦ disjoint_left.mp hdj.symm (mem_toList.mp hx) (he.symm ▸ mem_toList.mp hy)⟩
  have h1 : gain R E ∅ l = R E := by
    have h := gain_total R (l := E.toList) (E := E) ∅ (toList_toFinset _).le
    rw [Rank.val_empty,add_zero,empty_union,toList_toFinset] at h
    unfold l
    rw [gain_append,h,gain_zero _ _ (by rw [toList_toFinset]; exact hdj.symm),add_zero]
  have h2 : gain R E ∅ m = 0 := by
    have h := gain_total R (l := E.toList) (E := E) D (toList_toFinset _).le
    rw [toList_toFinset,union_sdiff_of_subset hd,hM,base.rank] at h
    unfold m
    rw [gain_append,gain_zero _ _ (by rw [toList_toFinset]; exact hdj.symm),
      zero_add,empty_union,toList_toFinset]
    omega
  have ht := radix_cost R (E := E) sdiff_subset hl hs
  have ht' := radix_cost R (E := E) sdiff_subset hm hs
  rw [h1,radix_eq S hl hm hnl hnm hsep,hM] at ht
  rw [h2,hM,Nat.dist_zero_left] at ht'
  exact (Nat.dist_tri_left' _ _).trans ((Nat.add_le_add ht ht').trans_eq (two_mul _).symm)

end Rota.Dense
