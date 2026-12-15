import Arithmetic.Arrangements.Curves.ElmSecond
import Arithmetic.Arrangements.Curves.ElmExact

/-!
Minimize over a half orbit. Two exact sequences then compare
the given pair against an entirely arbitrary finite probe.
-/
noncomputable section
namespace Elm
open Orbit Module

theorem rise (f : ℕ → ℕ) : ∃ n, f n ≤ f (n+1) := by
  by_contra! h
  have g (m : ℕ) : f m + m ≤ f 0 := by
    induction m with
    | zero => simp
    | succ m ih => have := h m; omega
  have := g (f 0 + 1)
  omega

variable {K : Type} [Field K] [Cubic K] [DecidableEq K]
  {t : Dot K}

abbrev left (K : Type) [Field K] [Cubic K] := (M K 7).both (M K 7)
abbrev right (t : Dot K) := (N t 3).both (M K 11)

theorem two_steps (X : Rep K) {p q : Dot K} (r : Triple p q t)
    (hr : h (N p.flip 9) X ≤ h (N q 9) X) :
    h (left K) X ≤ h (right t) X := by
  have h₁ := h_bound (first p r.np) X
  have h₂ := h_bound (second r) X
  rw [h_both] at h₂
  rw [right,h_both X (N t 3) (M K 11)]
  exact h₁.trans ((Nat.add_le_add_left hr _).trans h₂)

theorem compare (X : Rep K) (ht : Endless t) :
    h (left K) X ≤ h (right t) X := by
  let a : ℕ → ℤ := fun n => (n+3:ℤ)
  have e (n : ℕ) : ∃ p : Dot K, p.pt = a n • t.pt :=
    ht.times (by unfold a; omega)
  choose Q hQ using e
  obtain ⟨n,hn⟩ := rise (fun j => h (N (Q j) 9) X)
  let p := (Q n).flip
  let q := Q (n+1)
  have hp : p.pt = (-a n) • t.pt := by rw [neg_smul,← hQ,←neg_pt]
  have hq : q.pt = a (n+1) • t.pt := hQ _
  have r : Triple p q t := by
    have hh : -a n + a (n+1) = 1 := by unfold a; push_cast; ring
    have htt : t.pt = (1:ℤ) • t.pt := (one_zsmul _).symm
    refine ⟨ht.height hp ?_,ht.height hq ?_,ht.nonzero,ht.away hp hq ?_ ?_,ht.away hp htt ?_ ?_,
      ht.away hq htt ?_ ?_,by rw [hp,hq,←add_smul,hh,one_zsmul]⟩
    all_goals dsimp only [a]; omega
  apply two_steps X r
  rw [show p.flip = Q n from flip_flip _]
  exact hn

omit [DecidableEq K] in
theorem dimensions (t : Dot K) :
    finrank K (left K).S = 14 ∧ finrank K (left K).T = 20 ∧
    finrank K (right t).S = 14 ∧ finrank K (right t).T = 20 := by
  simp only [rep,free,twist,Rep.both,finrank_prod,dim_pointed]
  rw [dim_plain K (by decide),dim_plain K (by decide),dim_plain K (by decide),dim_plain K (by decide)]
  decide

end Elm
