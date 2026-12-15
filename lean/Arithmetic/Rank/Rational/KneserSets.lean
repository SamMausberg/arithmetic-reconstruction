import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-!
# Set exchanges on a layer of the Boolean lattice

A walk changes at most one element at each step and preserves any
element common to the endpoints. Its dual walks through the complements.
-/
namespace RankGap.Kneser
open Finset

variable {α β : Type*} [DecidableEq α] {E A B C D R : Finset α} {m k d : ℕ}

def Good (E : Finset α) (m : ℕ) (A : Finset α) : Prop := A ⊆ E ∧ A.card = m

omit [DecidableEq α] in
theorem superset (h : R ⊆ E) (hs : R.card ≤ m) (hm : m ≤ E.card) :
    ∃ A, Good E m A ∧ R ⊆ A := by
  obtain ⟨A,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq h hs hm
  exact ⟨A,⟨h₂,h₃⟩,h₁⟩

theorem avoid (hr : R ⊆ E) (hs : R.card ≤ m) (h : Disjoint R D)
    (hm : m + D.card ≤ E.card) : ∃ A, Good E m A ∧ R ⊆ A ∧ Disjoint A D := by
  have hx : R ⊆ E \ D := fun x hx => mem_sdiff.mpr ⟨hr hx,disjoint_left.mp h hx⟩
  have hh : E.card ≤ (E \ D).card + D.card := card_le_card_sdiff_add_card
  obtain ⟨A,ha,hR⟩ := superset hx hs (show m ≤ (E \ D).card by omega)
  exact ⟨A,⟨fun x hx => (mem_sdiff.mp (ha.1 hx)).1, ha.2⟩,hR,
    disjoint_left.mpr fun x hx => (mem_sdiff.mp (ha.1 hx)).2⟩

structure Chain (E : Finset α) (m : ℕ) (A B : Finset α) (d : ℕ) where
  atStep : ℕ → Finset α
  first : atStep 0 = A
  last : atStep d = B
  good : ∀ i ≤ d, Good E m (atStep i)
  consecutive : ∀ i < d, (atStep i ∪ atStep (i+1)).card ≤ m+1

theorem path (ha : Good E m A) (hb : Good E m B) :
    ∃ p : Chain E m A B (A \ B).card, ∀ i ≤ (A \ B).card, A ∩ B ⊆ p.atStep i := by
  suffices ∀ d, (A \ B).card = d →
      ∃ p : Chain E m A B d, ∀ i ≤ d, A ∩ B ⊆ p.atStep i
    from this _ rfl
  intro d
  induction d generalizing A with
  | zero =>
    intro hd
    have he := eq_of_subset_of_card_le
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd)) (ha.2.trans hb.2.symm).ge
    subst A
    exact ⟨⟨fun _ => B,rfl,rfl,fun _ _ => hb,fun i hi => by omega⟩,
      fun _ _ => inter_subset_left⟩
  | succ d ih =>
    intro hd
    have hd' : (B \ A).card = d+1 := by
      have h₁ := card_sdiff_add_card_inter A B
      have h₂ := card_sdiff_add_card_inter B A
      rw [inter_comm B A] at h₂
      rw [ha.2] at h₁
      rw [hb.2] at h₂
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B \ A).card by omega)
    obtain ⟨hxA,hxB⟩ := mem_sdiff.mp hx
    obtain ⟨hyB,hyA⟩ := mem_sdiff.mp hy
    let C := insert y (A.erase x)
    have hc : Good E m C := by
      refine ⟨insert_subset (hb.1 hyB) ((erase_subset _ _).trans ha.1),?_⟩
      have hp := card_pos.mpr ⟨x,hxA⟩
      rw [show C = _ from rfl,card_insert_of_notMem (fun hh => hyA (mem_of_mem_erase hh)),
        card_erase_of_mem hxA]
      exact (Nat.sub_add_cancel hp).trans ha.2
    have he : C \ B = (A \ B).erase x := by
      ext z
      by_cases h : z = y
      · simp [h,C,hyB]
      simp [h,C,and_assoc]
    have hr : (C \ B).card = d := by rw [he,card_erase_of_mem hx,hd]; omega
    obtain ⟨p,hp⟩ := ih hc hr
    let q : ℕ → Finset α := fun n => Nat.casesOn (motive:=fun _ => Finset α) n A p.atStep
    have hsub : A ∩ B ⊆ C ∩ B := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,h₁⟩),h₂⟩
    have hcd : (A ∪ C).card ≤ m+1 := by
      have le : A ∪ C ⊆ insert y A :=
        union_subset (subset_insert _ _) (insert_subset_insert y (erase_subset _ _))
      exact (card_le_card le).trans (by rw [card_insert_of_notMem hyA,ha.2])
    refine ⟨⟨q,rfl,p.last,?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · exact ha
      · exact p.good i (by omega)
    · rintro (_|i) hi
      · change (A ∪ p.atStep 0).card ≤ _
        rwa [p.first]
      · exact p.consecutive i (by omega)
    · rintro (_|i) hi
      · exact inter_subset_left
      · exact hsub.trans (hp i (by omega))

theorem connected {f : Finset α → β} (ha : Good E m A) (hb : Good E m B)
    (hr : R ⊆ A) (hr' : R ⊆ B)
    (h : ∀ X Y, Good E m X → Good E m Y → R ⊆ X → R ⊆ Y →
      (X ∪ Y).card ≤ m+1 → f X = f Y) : f A = f B := by
  obtain ⟨p,hp⟩ := path ha hb
  have hs (i) (hi : i ≤ (A \ B).card) : R ⊆ p.atStep i :=
    (subset_inter hr hr').trans (hp i hi)
  have hh (i) (hi : i ≤ (A \ B).card) : f A = f (p.atStep i) := by
    induction i with
    | zero => rw [p.first]
    | succ i ih =>
      exact (ih (by omega)).trans (h _ _ (p.good i (by omega)) (p.good (i+1) hi)
        (hs _ (by omega)) (hs _ hi) (p.consecutive i hi))
  exact (hh _ le_rfl).trans (congrArg f p.last)

end RankGap.Kneser
