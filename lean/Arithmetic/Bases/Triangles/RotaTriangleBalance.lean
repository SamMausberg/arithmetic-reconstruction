import Arithmetic.Bases.Triangles.RotaTrianglePeel
import Mathlib.Algebra.Group.Fin.Basic

/-! # Reduction from nearly equal parts to the even-order theorem -/
noncomputable section
open scoped Classical
namespace Rota.Triangle
namespace Graph
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {G : Graph A B C} {m k d n : ℕ}

lemma balance (h : EvenAssertion) (he : Even m) (hm : 10^7 ≤ m) (hd : 150000000*d ≤ m)
    (hA : m ≤ Fintype.card A) (hB : m ≤ Fintype.card B) (hC : m ≤ Fintype.card C)
    (hs : Fintype.card A + Fintype.card B + Fintype.card C = 3*m + k)
    (hg : G.Balanced) (hn : G.Dense (m+k) d) : G.Decomp := by
  induction k generalizing A B C with
  | zero =>
    let a := (Fintype.equivFinOfCardEq (show Fintype.card A = m by omega)).symm
    let b := (Fintype.equivFinOfCardEq (show Fintype.card B = m by omega)).symm
    let c := (Fintype.equivFinOfCardEq (show Fintype.card C = m by omega)).symm
    exact decomp_of_pull a b c (h m d he hm hd _ (hg.pull a b c) (hn.pull a b c))
  | succ k ih =>
    have ha : Fintype.card A ≤ m+k.succ := by omega
    have hb : Fintype.card B ≤ m+k.succ := by omega
    have hc : Fintype.card C ≤ m+k.succ := by omega
    have ht : 3*d ≤ m+k.succ := by omega
    by_cases hx : m < Fintype.card A
    · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
      obtain ⟨T,hT⟩ := match_at hg hn hb hc ht a
      have := card_without a
      exact restore hT (ih (by omega) hB hC (by omega) (hg.peel hT) (hn.peel hT))
    by_cases hy : m < Fintype.card B
    · obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
      obtain ⟨T,hT⟩ := match_at hg.rotate hn.rotate hc ha ht b
      have := card_without b
      have hu := ih hA (by omega) hC (by omega)
        (hg.rotate.peel hT).rotate.rotate (hn.rotate.peel hT).rotate.rotate
      exact (restore hT hu.rotate).rotate.rotate
    · obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
      obtain ⟨T,hT⟩ := match_at hg.rotate.rotate hn.rotate.rotate ha hb ht c
      have := card_without c
      have hu := ih hA hB (by omega) (by omega)
        (hg.rotate.rotate.peel hT).rotate (hn.rotate.rotate.peel hT).rotate
      exact (restore hT hu.rotate.rotate).rotate

private lemma all_of_card {X : Type*} [Fintype X] (P : X → Prop)
    (he : Fintype.card X = n) (h : n ≤ {x | P x}.ncard + 0) (x : X) : P x := by
  have h' : {x | P x} = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    simpa [Set.ncard_univ,Nat.card_eq_fintype_card,he] using h
  exact (show x ∈ {x | P x} by rw [h']; exact Set.mem_univ _)

lemma full (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (hC : Fintype.card C = n) (hn : G.Dense n 0) : G.Decomp := by
  by_cases hz : n = 0
  · haveI : IsEmpty A := Fintype.card_eq_zero_iff.mp (hA.trans hz)
    haveI : IsEmpty B := Fintype.card_eq_zero_iff.mp (hB.trans hz)
    exact ⟨fun _ _ _ ↦ False, isEmptyElim,isEmptyElim,isEmptyElim,fun _ ↦ isEmptyElim⟩
  letI : NeZero n := ⟨hz⟩
  let a := Fintype.equivFinOfCardEq hA
  let b := Fintype.equivFinOfCardEq hB
  let c := Fintype.equivFinOfCardEq hC
  refine ⟨fun x y z ↦ a x + b y = c z,?_,?_,?_,?_⟩
  · intro x y z _
    exact ⟨all_of_card _ hB (hn.a x) y,all_of_card _ hC (hn.b y) z,all_of_card _ hA (hn.c z) x⟩
  · intro x y _
    exact ⟨c.symm (a x+b y),(c.apply_symm_apply _).symm,
      fun z hz ↦ c.injective (hz.symm.trans (c.apply_symm_apply _).symm)⟩
  · intro y z _
    refine ⟨a.symm (c z-b y),by simp,?_⟩
    intro x hx
    apply a.injective
    rw [a.apply_symm_apply,← hx,add_sub_cancel_right]
  · intro z x _
    refine ⟨b.symm (c z-a x),by simp,?_⟩
    intro y hy
    apply b.injective
    rw [b.apply_symm_apply,← hy,add_sub_cancel_left]

/-- One part may differ from the other two by d vertices. -/
lemma near (h : EvenAssertion) (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (hC : Fintype.card C ≤ n + d) (hC' : n ≤ Fintype.card C + d)
    (hd : 10^9*d ≤ n) (hg : G.Balanced) (hn : G.Dense n d) : G.Decomp := by
  by_cases he : d = 0
  · subst d
    exact full hA hB (by omega) hn
  let m := 2*((n-d)/2)
  let k := Fintype.card A + Fintype.card B + Fintype.card C - 3*m
  have hm : n ≤ m+d+1 := by unfold m; omega
  have hm' : m+d ≤ n := by unfold m; omega
  have hk : k ≤ 4*d+3 := by unfold k; omega
  have hpart : m + k ≤ n + 5*d := by unfold k; omega
  refine balance (m := m) (d := 6*d) (k := k) h (even_two_mul _) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by unfold k; omega) hg ?_
  constructor
  · intro x
    have := hn.a x
    omega
  · intro y
    have := hn.b y
    omega
  · intro z
    have := hn.c z
    omega

end Graph
end Rota.Triangle
