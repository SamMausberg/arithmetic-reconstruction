import Arithmetic.Readers.StoragePolyCuts
import Mathlib.Data.Finset.Powerset

/-!
Integral polymatroid intersection by induction on ground-set size and
target value. Tight cuts split into two smaller problems. Without a
nontrivial tight cut, take one unit at a common nonloop.
-/
namespace ExactStorage.PolyRank

variable {E : Type*} [DecidableEq E]
variable {r q : PolyRank E} {s : Finset E} {k : ℕ}

theorem AllCuts.realize (h : AllCuts r q s k) (n : ℕ) (len : s.card + k ≤ n) :
    ∃ x : E → ℕ, r.Feasible s x ∧ q.Feasible s x ∧ k ≤ ∑ e ∈ s, x e := by
  induction n generalizing r q s k with
  | zero =>
    exact ⟨fun _ => 0,by simp [Feasible],by simp [Feasible],by omega⟩
  | succ n ih =>
    rcases k with _|k
    · exact ⟨fun _ => 0,by simp [Feasible],by simp [Feasible],Nat.zero_le _⟩
    by_cases cut : ∃ t ⊆ s, t ≠ ∅ ∧ t ≠ s ∧ k+1 = r t + q (s \ t)
    · obtain ⟨t,ht,nt,ns,tight⟩ := cut
      have lt := Finset.card_lt_card (show t ⊂ s from ⟨ht,fun h => ns (Finset.Subset.antisymm ht h)⟩)
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nt)
      have size := Finset.card_sdiff_of_subset ht
      obtain ⟨x,rx,qx,lx⟩ := ih (h.restrict ht tight) (by omega)
      have ts : s \ (s \ t) = t := diff_diff ht
      have oth := h.swap.restrict (t:=s\t) Finset.sdiff_subset (by rw [ts,Nat.add_comm (q _)]; exact tight)
      rw [ts] at oth
      obtain ⟨y,qy,ry,ly⟩ := ih oth (by omega)
      refine ⟨combine t x y,combine_feasible rx ry,combine_swap ht qx qy,?_⟩
      rw [sum_combine,Finset.inter_eq_right.mpr ht]
      omega
    · have slack : ∀ t ⊆ s, t ≠ ∅ → t ≠ s → k+1 ≠ r t + q (s \ t) :=
        fun t h1 h2 h3 h4 => cut ⟨t,h1,h2,h3,h4⟩
      obtain ⟨e,he,a,b⟩ := h.nonloop (Nat.succ_pos k)
      obtain ⟨x,rx,qx,lx⟩ := ih (h.reduce slack a b) (by omega)
      exact ⟨plusOne x e,rx.augment,qx.augment,by rw [sum_plusOne,if_pos he]; omega⟩

theorem weak_bound {x : E → ℕ} (a : r.Feasible s x) (b : q.Feasible s x)
    {t : Finset E} (h : t ⊆ s) : (∑ e ∈ s, x e) ≤ r t + q (s \ t) := by
  rw [←Finset.sum_sdiff h,Nat.add_comm]
  exact Nat.add_le_add (a _ h) (b _ Finset.sdiff_subset)

/-- An integral common independent vector and its matching cut bound. -/
theorem intersection (r q : PolyRank E) (s : Finset E) :
    ∃ (x : E → ℕ) (t : Finset E), t ⊆ s ∧ r.Feasible s x ∧ q.Feasible s x ∧
      (∑ e ∈ s, x e) = r t + q (s \ t) := by
  obtain ⟨t,ht,m⟩ := Finset.exists_min_image s.powerset
    (fun u => r u + q (s \ u)) ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have ht' := Finset.mem_powerset.mp ht
  have h : AllCuts r q s (r t + q (s \ t)) :=
    fun u hu => m u (Finset.mem_powerset.mpr hu)
  obtain ⟨x,a,b,l⟩ := h.realize _ le_rfl
  exact ⟨x,t,ht',a,b,le_antisymm (weak_bound a b ht') l⟩

end ExactStorage.PolyRank
