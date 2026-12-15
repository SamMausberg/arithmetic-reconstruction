import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

/-!
# Recovering positive single-conclusion rules

Natural-valued tables, so this file covers the case in which every goal is
reachable at finite integral cost. A cut pays for a fact once and makes it
available for all subsequent steps. Arbitrarily many uses of the paid fact
are allowed. The paper treats infinity, positive real costs and joint goals.
-/

namespace Prices14

variable {V : Type*} [DecidableEq V]

abbrev Rules (V : Type*) := Finset V → V → ℕ → Prop

inductive Proof (R : Rules V) : Finset V → V → ℕ → Prop
  | given {S h} (mem : h ∈ S) : Proof R S h 0
  | applyRule {A S h n} (sub : A ⊆ S) (rule : R A h n) : Proof R S h n
  | cut {S h g u v} (new : g ∉ S) (diff : g ≠ h)
      (left : Proof R S g u) (right : Proof R (insert g S) h v) :
      Proof R S h (u+v)

structure Table (V : Type*) [DecidableEq V] where
  d : Finset V → V → ℕ
  zero : ∀ S h, d S h = 0 ↔ h ∈ S
  mono : ∀ {A S}, A ⊆ S → ∀ h, d S h ≤ d A h
  split : ∀ S h g, d S h ≤ d S g + d (insert g S) h

variable (D : Table V)

def Core : Rules V := fun S h n =>
  n = D.d S h ∧ h ∉ S ∧
  (∀ A, A ⊂ S → D.d S h < D.d A h) ∧
  ∀ g, g ∉ S → g ≠ h → D.d S h < D.d S g + D.d (insert g S) h

def Presents (R : Rules V) : Prop :=
  (∀ S h, Proof R S h (D.d S h)) ∧
  ∀ S h n, Proof R S h n → D.d S h ≤ n

theorem forced {R : Rules V} (rep : Presents D R) {S h n}
    (keep : Core D S h n) : R S h n := by
  rcases keep with ⟨rfl, hn, small, strict⟩
  generalize heq : D.d S h = n
  have hp : Proof R S h n := heq ▸ rep.1 S h
  cases hp with
  | given hm => exact (hn hm).elim
  | @applyRule A _ _ _ sub rule =>
    have eq : A = S := by
      by_contra ne
      have lt := small A (⟨sub, fun hs => ne (Finset.Subset.antisymm sub hs)⟩)
      have le := rep.2 A h _ (.applyRule Finset.Subset.rfl rule)
      omega
    exact eq ▸ rule
  | @cut _ _ g u v hnew hd left right =>
    have lt := strict g hnew hd
    have l := rep.2 _ _ _ left
    have r := rep.2 _ _ _ right
    omega

theorem sound {S h n} (p : Proof (Core D) S h n) : D.d S h ≤ n := by
  induction p with
  | given hm => exact ((D.zero _ _).mpr hm).le
  | applyRule sub rule => exact (D.mono sub _).trans rule.1.ge
  | cut _ _ _ _ l r => exact (D.split _ _ _).trans (Nat.add_le_add l r)

theorem weaken {R : Rules V} {A S h n} (p : Proof R A h n) (sub : A ⊆ S) :
    ∃ m, m ≤ n ∧ Proof R S h m := by
  induction p generalizing S with
  | given hm => exact ⟨0,le_rfl,.given (sub hm)⟩
  | applyRule smaller rule => exact ⟨_,le_rfl,.applyRule (smaller.trans sub) rule⟩
  | @cut A h g u v _ hd _ _ left right =>
    by_cases hm : g ∈ S
    · obtain ⟨m,hx,p⟩ := right (Finset.insert_subset hm sub)
      exact ⟨m, by omega, p⟩
    · obtain ⟨s,hs,p⟩ := left sub
      obtain ⟨t,ht,q⟩ := right (Finset.insert_subset_insert g sub)
      exact ⟨s+t,Nat.add_le_add hs ht,.cut hm hd p q⟩

theorem realize [Fintype V] (S : Finset V) (h : V) :
    Proof (Core D) S h (D.d S h) := by
  by_cases hn : h ∈ S
  · rw [(D.zero S h).mpr hn]
    exact .given hn
  by_cases hs : ∀ A, A ⊂ S → D.d S h < D.d A h
  · by_cases ht : ∀ g, g ∉ S → g ≠ h → D.d S h < D.d S g + D.d (insert g S) h
    · exact .applyRule Finset.Subset.rfl ⟨rfl,hn,hs,ht⟩
    push_neg at ht
    obtain ⟨g,hg,hd,le⟩ := ht
    have h1 : D.d S g ≠ 0 := mt (D.zero _ _).mp hg
    have h2 : D.d (insert g S) h ≠ 0 := by
      rw [ne_eq,D.zero,Finset.mem_insert]
      exact fun e => e.elim (Ne.symm hd) hn
    have eq := le_antisymm (D.split S h g) le
    have p := realize S g
    have q := realize (insert g S) h
    rw [eq]
    exact .cut hg hd p q
  push_neg at hs
  obtain ⟨A,ha,le⟩ := hs
  have less := Finset.card_lt_card ha
  have eq := le_antisymm (D.mono ha.1 h) le
  obtain ⟨m,hm,p⟩ := weaken (realize A h) ha.1
  have low := sound D p
  have meq : m = D.d S h := by omega
  exact meq ▸ p
termination_by D.d S h * (Fintype.card V + 1) + S.card
decreasing_by
  all_goals
    first
    | rw [eq]; omega
    | have card1 := Finset.card_le_univ S
      have card2 := Finset.card_le_univ (insert g S)
      have l1 := Nat.mul_le_mul_right (Fintype.card V + 1) (show D.d S g + 1 ≤ D.d S h by omega)
      have l2 := Nat.mul_le_mul_right (Fintype.card V + 1)
        (show D.d (insert g S) h + 1 ≤ D.d S h by omega)
      rw [Nat.add_mul, Nat.one_mul] at l1 l2
      omega

theorem presentation [Fintype V] : Presents D (Core D) :=
  ⟨realize D, fun _ _ _ p => sound D p⟩

end Prices14
