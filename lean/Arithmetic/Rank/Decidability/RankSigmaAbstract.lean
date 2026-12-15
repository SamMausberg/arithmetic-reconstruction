import Mathlib.Computability.Reduce

/-!
An abstract dovetailing process. Test candidates from zero upwards, with
an unbounded search for a counterexample to each. The candidate sequence
is bounded exactly when one candidate has no counterexample.
-/
namespace RankUniversal.Search

abbrev Predicate := (Fin 3 → ℕ) → ℕ

def ask (e a t : ℕ) (i : Fin 3) : ℕ := if i = 0 then e else if i = 1 then a else t

variable (g : Predicate) (e : ℕ)

def Hole := ∃ a, ∀ t, g (ask e a t) = 0

def advance (z : ℕ × ℕ) :=
  if g (ask e z.1 z.2) = 0 then (z.1,z.2+1) else (z.1+1,0)

def pair : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | r+1 => advance g e (pair r)

theorem pair_le {a : ℕ} (h : ∀ t, g (ask e a t) = 0) (r : ℕ) :
    (pair g e r).1 ≤ a := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [pair,advance]
    split
    · exact ih
    next ht =>
      have hn : (pair g e r).1 ≠ a := by
        intro he
        rw [he,h] at ht
        contradiction
      exact Nat.succ_le_of_lt (lt_of_le_of_ne ih hn)

theorem pair_reaches (h : ¬Hole g e) (a : ℕ) : ∃ r, pair g e r = (a,0) := by
  unfold Hole at h
  push_neg at h
  induction a with
  | zero => exact ⟨0,rfl⟩
  | succ a ih =>
    obtain ⟨r,hr⟩ := ih
    let t := Nat.find (h a)
    have h₁ : g (ask e a t) ≠ 0 := Nat.find_spec (h a)
    have h₀ (i : ℕ) (hi : i < t) : g (ask e a i) = 0 :=
      not_not.mp (Nat.find_min (h a) hi)
    have he (i : ℕ) (hi : i ≤ t) : pair g e (r+i) = (a,i) := by
      induction i with
      | zero => exact hr
      | succ i ih =>
        rw [← Nat.add_assoc,pair,ih (by omega),advance,if_pos (h₀ i hi)]
    refine ⟨r+t+1,?_⟩
    rw [pair,he t le_rfl,advance,if_neg h₁]

theorem bounded_iff : (∃ k, ∀ r, (pair g e r).1 ≤ k) ↔ Hole g e := by
  constructor
  · rintro ⟨k,hk⟩
    by_contra h
    obtain ⟨r,hr⟩ := pair_reaches g e h (k+1)
    have := hk r
    rw [hr] at this
    exact Nat.not_succ_le_self k this
  · rintro ⟨a,ha⟩
    exact ⟨a,pair_le g e ha⟩

theorem bounded_stable {c : ℕ → ℕ} (hc : Monotone c)
    (hb : ∃ k, ∀ t, c t ≤ k) : ∃ j, ∀ t ≥ j, c t = c j := by
  obtain ⟨k,hk⟩ := hb
  induction k with
  | zero => exact ⟨0,fun t _ => by have := hk t; have := hk 0; omega⟩
  | succ k ih =>
    by_cases h : ∃ n, c n = k+1
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,fun t ht => le_antisymm ((hk t).trans hn.symm.le) (hc ht)⟩
    · push_neg at h
      exact ih (fun t => Nat.le_of_lt_succ (lt_of_le_of_ne (hk t) (h t)))

end RankUniversal.Search
