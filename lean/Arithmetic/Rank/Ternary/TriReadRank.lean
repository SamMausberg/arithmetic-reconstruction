import Arithmetic.Rank.Ternary.TriExtract
import Arithmetic.Rank.Ternary.TriArithmetic

/-!
# Error propagation in a noncommutative expression

Every occurrence of a binary gate costs at most one copy of its
individual rank error. Shared subterms are allowed.
-/

namespace RankGap.Ternary.Arithmetic

open Module Transfer NCPoly

variable {Γ K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Y : Token Γ → End K V) (d : ℕ)

def bounded (L : List (Gate (Token Γ))) := ∀ g ∈ L, rk (g.residual Y) ≤ d

theorem bounded_cons (g : Gate (Token Γ)) (L : List (Gate (Token Γ))) :
    bounded Y d (g :: L) ↔ rk (g.residual Y) ≤ d ∧ bounded Y d L := by
  simp [bounded]

theorem bounded_append (L M : List (Gate (Token Γ))) :
    bounded Y d (L ++ M) ↔ bounded Y d L ∧ bounded Y d M := by
  simp only [bounded,List.mem_append]
  constructor
  · exact fun h => ⟨fun g hg => h g (.inl hg),fun g hg => h g (.inr hg)⟩
  · rintro ⟨a,b⟩ g (h|h)
    · exact a g h
    · exact b g h

variable [FiniteDimensional K V]

theorem literal_bound (n : ℕ) (h : bounded Y d (literal n)) :
    Near (Y (.inl (.nat n))) (n : End K V) ((literal (Γ:=Γ) n).length*d) := by
  induction n with
  | zero =>
    rw [literal,bounded_cons] at h
    have t : Near (0+0) (Y (.inl (.nat 0))) d := h.1
    simpa only [literal,List.length_singleton,one_mul,Nat.cast_zero,zero_add] using t.symm
  | succ n ih =>
    rw [literal,bounded_cons] at h
    have t : Near (Y (.inl (.nat n)) + 1) (Y (.inl (.nat (n+1)))) d := h.1
    rw [literal,List.length_cons,Nat.add_mul,one_mul,Nat.cast_succ]
    exact (t.symm.trans ((ih h.2).add (Near.refl _))).mono (by omega)

theorem rule_bound (a : Expr Γ) (h : bounded Y d (rules a)) :
    Near (Y (.inl a)) (eval (input Y) a) ((rules a).length*d) := by
  induction a with
  | var _ => simpa only [rules,List.length_nil,Nat.zero_mul] using Near.refl (Y (.inl (.var _)))
  | nat n => exact literal_bound Y d n h
  | neg a ih =>
    rw [rules,bounded_cons] at h
    have t : Near (Y (.inl a) + Y (.inl (.neg a))) 0 d := h.1
    rw [add_comm] at t
    rw [rules,List.length_cons,Nat.add_mul,one_mul,eval]
    exact ((Stable.zero_sum t).trans (ih h.2).neg).mono (by omega)
  | add a b ia ib =>
    rw [rules,bounded_cons,bounded_append] at h
    have t : Near (Y (.inl a)+Y (.inl b)) (Y (.inl (.add a b))) d := h.1
    rw [rules,List.length_cons,List.length_append,Nat.add_mul,Nat.add_mul,one_mul,eval]
    exact (t.symm.trans ((ia h.2.1).add (ib h.2.2))).mono (by omega)
  | mul a b ia ib =>
    rw [rules,bounded_cons,bounded_append] at h
    have t : Near (Y (.inl (.mul a b))) (Y (.inl a)*Y (.inl b)) d := h.1
    rw [rules,List.length_cons,List.length_append,Nat.add_mul,Nat.add_mul,one_mul,eval]
    exact (t.trans ((ia h.2.1).mul (ib h.2.2))).mono (by omega)

end RankGap.Ternary.Arithmetic
