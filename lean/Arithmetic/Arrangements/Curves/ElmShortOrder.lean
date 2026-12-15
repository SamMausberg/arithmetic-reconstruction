import Arithmetic.Arrangements.Curves.ElmShort

noncomputable section
namespace Elm.Shorter
open Orbit Module
variable {K : Type} [Field K] [Cubic K] [DecidableEq K] {p q t : Dot K}

theorem combine (X : Rep K) (r : Triple p q t)
    (h₀ : h (N q 5) X ≤ h (N p.flip 5) X) : h (A t) X ≤ h (B K) X := by
  have h₁ := h_bound (first r) X
  have h₂ := h_bound (second p r.np) X
  rw [h_both] at h₂
  rw [B,h_both X (M K 2) (M K 6)]
  exact h₁.trans ((Nat.add_le_add_left h₀ _).trans h₂)

theorem compare (X : Rep K) (ht : Endless t) :
    h (A t) X ≤ h (B K) X := by
  let a : ℕ → ℤ := fun n => -(n+3:ℤ)
  have e (n : ℕ) : ∃ p : Dot K, p.pt = a n • t.pt :=
    ht.times (by unfold a; omega)
  choose Q hQ using e
  obtain ⟨n,hn⟩ := rise (fun j => h (N (Q j) 5) X)
  let p := (Q (n+1)).flip
  let q := Q n
  have hp : p.pt = (-a (n+1)) • t.pt := by rw [neg_smul,← hQ,←neg_pt]
  have hq : q.pt = a n • t.pt := hQ _
  have r : Triple p q t := by
    have hh : -a (n+1) + a n = 1 := by unfold a; push_cast; ring
    have htt : t.pt = (1:ℤ) • t.pt := (one_zsmul _).symm
    refine ⟨ht.height hp ?_,ht.height hq ?_,ht.nonzero,ht.away hp hq ?_ ?_,ht.away hp htt ?_ ?_,
      ht.away hq htt ?_ ?_,by rw [hp,hq,←add_smul,hh,one_zsmul]⟩
    all_goals dsimp only [a]; omega
  apply combine X r
  rw [show p.flip = Q (n+1) from flip_flip _]
  exact hn

omit [DecidableEq K] in
theorem shape (t : Dot K) :
    finrank K (A t).S = 8 ∧ finrank K (A t).T = 14 ∧
    finrank K (B K).S = 8 ∧ finrank K (B K).T = 14 := by
  simp only [rep,free,twist,Rep.both,finrank_prod,dim_pointed]
  rw [dim_plain K (by decide),dim_plain K (by decide),dim_plain K (by decide),
    dim_plain K (by decide),dim_plain K (by decide),dim_plain K (by decide)]
  decide

end Elm.Shorter
