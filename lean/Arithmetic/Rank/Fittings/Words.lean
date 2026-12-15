import Arithmetic.Rank.Fittings.Cycle

/-!
Permutation words for each of the 17 tests. A transposition of coincident
positions represents the identity, in particular in the smallest block size.
-/

namespace RankGap.Graph922.Cycle

open RankGap Letter

variable {N : ℕ}

noncomputable section

def perm (f : I N → I N) (h : Function.Injective f) : Equiv.Perm (I N) :=
  Equiv.ofBijective f ⟨h,Finite.injective_iff_surjective.mp h⟩

def word (N : ℕ) (l : Letter) : Equiv.Perm (I N) :=
  let a := perm (N := N) next next_injective
  let c := perm (N := N) toggle toggle_involutive.injective
  let t := perm (N := N) weave weave_injective
  let r := perm (N := N) flip flip_involutive.injective
  match l with
  | ref => 1
  | A => a
  | C => c
  | T => t
  | R => r
  | D => a*a
  | E => t*a
  | F => c*a
  | G => a*c
  | H => a*a*c

variable (hn : 0 < N)

def leftEnd : Case → I N
  | .grf => reserve0 hn
  | _ => first0 hn

def rightEnd : Case → I N
  | .tde => first1 hn
  | .grf => reserve1 hn
  | _ => first0 hn

theorem regular {t : Case} (ha : t ≠ .tde) (hb : t ≠ .grf) :
    leftEnd hn t = rightEnd hn t := by
  cases t <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim

theorem deviation (t : Case) :
    word N (triple t).2.2 =
      Equiv.swap (leftEnd hn t) (rightEnd hn t) *
      (word N (triple t).2.1 * word N (triple t).1) := by
  by_cases h : t = .tde
  · subst t
    apply Equiv.ext
    intro x
    change weave (next x) = Equiv.swap (first0 hn) (first1 hn) (next (next (weave x)))
    rw [next_next]
    exact weave_next hn x
  by_cases g : t = .grf
  · subst t
    apply Equiv.ext
    intro x
    exact toggle_next hn x
  rw [regular hn h g, Equiv.swap_self, show Equiv.refl (I N) = (1 : Equiv.Perm (I N)) from rfl, one_mul]
  by_cases d : t = .dch
  · subst t
    apply Equiv.ext
    intro x
    change next (next (toggle x)) = toggle (next (next x))
    rw [next_next, next_next, toggle_twice]
  cases t <;> first | exact (d rfl).elim | exact (h rfl).elim | exact (g rfl).elim |
    simp [triple, word]

end
end RankGap.Graph922.Cycle
