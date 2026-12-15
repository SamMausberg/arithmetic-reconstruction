import Arithmetic.Rank.Rational.KneserSpan

/-! A sharp dimension inequality and rigidity at equality for the complement
of a Kneser graph, using only ordinary linear algebra over a field. -/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section

variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {E A B C : Finset α} {m n : ℕ}

theorem division {t m : ℕ} (hm : 0 < m) (ht : 2*m < t) :
    ∃ k s : ℕ, 0 < s ∧ s ≤ m ∧ t = m+s+k*m := by
  let u := t - (m+1)
  have h₁ := Nat.mod_lt u hm
  have h₂ := Nat.mod_add_div u m
  refine ⟨u/m,u%m+1,Nat.succ_pos _,h₁,?_⟩
  rw [Nat.mul_comm (u/m)]
  omega

namespace Family
variable {P : Finset α → End K W} (F : Family E m n P)
include F

omit [DecidableEq α] in
theorem joint (ha : Good E m A) (hb : Good E m B) (hab : Disjoint A B) :
    (P A + P B) * (P A + P B) = P A + P B ∧ rk (P A + P B) = 2*n := by
  have h₁ := F.2.2 _ _ ha hb hab
  have h₂ := F.2.2 _ _ hb ha hab.symm
  constructor
  · rw [add_mul,mul_add,mul_add,F.1 _ ha,F.1 _ hb,h₁,h₂,add_zero,zero_add]
  rw [rk_orth_add (F.1 _ ha) (F.1 _ hb) h₁ h₂,F.2.1 _ ha,F.2.1 _ hb,two_mul]

theorem on_string (w : ℕ → Finset α) (hw : ∀ i, Good E m (w i))
    (hs : ∀ i, (w i ∪ w (i+1)).card ≤ m+1)
    (i j k : ℕ) (hk : m+j+k*m ≤ E.card) :
    dim (strip (fun t => LinearMap.range (P (w t))) i j) + k*n ≤ finrank K W := by
  let D := strip w i j
  have hd : D.card ≤ m+j := card_strip w (fun t => (hw t).2) hs i j
  have hk' : k*m ≤ (E \ D).card := by
    have hl : E.card ≤ (E \ D).card+D.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨T,_,hr,hz⟩ := F.pack_away _ sdiff_subset _ hk'
  have he : strip (fun t => LinearMap.range (P (w t))) i j ≤ LinearMap.ker T := by
    apply strip_le
    intro a ha
    have hg : w (i+a) ⊆ D := strip_sub w i j ha
    have dh : Disjoint (w (i+a)) (E \ D) := Disjoint.mono_left hg disjoint_sdiff
    exact LinearMap.range_le_ker_iff.mpr (hz _ (hw _) dh).1
  rw [← hr,Nat.add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono he) _).trans_eq (rk_null T)

theorem deficit (hm : 0 < m) (ht : 2*m < E.card)
    (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (hab : Disjoint A B) (hsub : C ⊆ A ∪ B) :
    E.card*n ≤ m*finrank K W ∧
      rk ((P A+P B)*P C-P C) ≤ (m+m)*(m*finrank K W-E.card*n) := by
  obtain ⟨p,t,ht',hc'⟩ := via ha hb hc hab hsub
  have hu : (A ∪ B).card = m+m := by rw [card_union_of_disjoint hab,ha.2,hb.2]
  have hB : (A ∪ B) \ A = B := by
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,disjoint_left.mp hab.symm h⟩⟩
  have hw (i : ℕ) : Good E m (p.cycle i) :=
    ⟨(p.cycle_good hu hm i).1.trans (union_subset ha.1 hb.1),(p.cycle_good hu hm i).2⟩
  let f := fun i => LinearMap.range (P (p.cycle i))
  let h := fun (i j : ℕ) => dim (strip f i j)
  have hp (j : ℕ) : h (m+m) j = h 0 j := by
    unfold h
    rw [strip_period f j (p:=m+m) (by intro i; simp only [f,p.cycle_period])]
  have h₀ (i : ℕ) : h i 0 = n := F.2.1 _ (hw i)
  have hi (i) : LinearMap.range (P (p.cycle i) + P (p.cycle (i+m))) ≤
      strip f i m := by
    apply (LinearMap.range_add_le _ _).trans
    exact sup_le (strip_sub f i m (Nat.zero_le m)) (strip_sub f i m le_rfl)
  have h₁ (i) : 2*n ≤ h i m := by
    have he := (F.joint (hw i) (hw (i+m)) (p.disjoint_opp hB hm i)).2
    rw [← he]
    exact Submodule.finrank_mono (hi i)
  obtain ⟨k,s,hs,hs',he⟩ := division hm ht
  have h₂ (i : ℕ) : h i s + k*n ≤ finrank K W :=
    F.on_string p.cycle hw (p.cycle_step hu hB hm) i s k he.ge
  have h₃ := cyclic h (by omega : 0 < m+m) hs hs' hp h₀ h₁ h₂ (fun i j _ => submod f i j)
  have heq : (m+s)*n+m*(k*n) = E.card*n := by rw [he]; ring
  rw [heq] at h₃
  refine ⟨h₃.1,?_⟩
  have hd := hi 0
  rw [zero_add,p.cycle_first hm 0 (by omega),p.first,p.cycle_first hm m le_rfl,p.last] at hd
  have hx := strip_sub f 0 m ht'
  unfold f at hx
  rw [zero_add,p.cycle_first hm t ht',hc'] at hx
  let R := P A + P B
  let S := R*P C - P C
  have hh : LinearMap.range S ≤ strip f 0 m := by
    rintro _ ⟨z,rfl⟩
    exact Submodule.sub_mem _ (hd (show R (P C z) ∈ LinearMap.range R from ⟨_,rfl⟩)) (hx ⟨z,rfl⟩)
  have hs : R*S = 0 := by
    unfold S
    rw [mul_sub,←mul_assoc,show R*R=R from (F.joint ha hb hab).1,sub_self]
  have hz : Disjoint (LinearMap.range R) (LinearMap.range S) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    calc
      R u = (R*R) u := by rw [show R*R=R from (F.joint ha hb hab).1]
      _ = (R*S) v := congrArg R hv.symm
      _ = 0 := by rw [hs]; rfl
  have hh' := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range R) (LinearMap.range S)
  rw [hz.eq_bot,finrank_bot,add_zero] at hh'
  have hrr : 2*n + rk S ≤ h 0 m := by
    rw [← (F.joint ha hb hab).2]
    exact hh'.symm.trans_le (Submodule.finrank_mono (sup_le hd hh))
  exact Nat.le_of_add_le_add_left (hrr.trans h₃.2)

theorem span (hm : 0 < m) (ht : 2*m < E.card)
    (ha : Good E m A) (hb : Good E m B) (hc : Good E m C)
    (hab : Disjoint A B) (hsub : C ⊆ A ∪ B) :
    E.card*n ≤ m*finrank K W ∧ (E.card*n = m*finrank K W →
      LinearMap.range (P C) ≤ LinearMap.range (P A+P B)) := by
  obtain ⟨hl,hu⟩ := F.deficit hm ht ha hb hc hab hsub
  refine ⟨hl,fun he => ?_⟩
  rw [he, Nat.sub_self, Nat.mul_zero] at hu
  have he' := sub_eq_zero.mp (LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu)))
  exact he' ▸ (show LinearMap.range ((P A + P B)*P C) ≤ LinearMap.range (P A + P B) from
    LinearMap.range_comp_le_range _ _)

theorem lower (hm : 0 < m) (ht : 2*m < E.card) :
    E.card*n ≤ m*finrank K W := by
  obtain ⟨A,ha,hc⟩ := le_card_iff_exists_subset_card.mp (show m ≤ E.card by omega)
  obtain ⟨B,hb,_,hd⟩ := avoid (R := ∅) (E:=E) (m:=m) (D:=A) (empty_subset _)
    (by simp) (by simp) (by omega)
  exact (F.span hm ht ⟨ha,hc⟩ hb ⟨ha,hc⟩ hd.symm subset_union_left).1

end Family
end
end RankGap.Kneser
