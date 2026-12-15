import Arithmetic.Bases.FinalRow.RotaGPRank
import Arithmetic.Bases.FinalRow.RotaGPCross

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-- Four nondegenerate neighbors of a nondegenerate center force
    at least three independent projected bivectors. -/
lemma pencil_excluded (x y : Quad K) (a b : Row → Quad K)
    (hxy : wedge x y ≠ 0) (hab : ∀ i, wedge (a i) (b i) ≠ 0)
    (h3 : ∀ U : Submodule K (Quad K), (∀ i, a i ∈ U) → 3 ≤ finrank K U)
    (h4 : ∀ U : Submodule K (Quad K), x ∈ U → (∀ i, a i ∈ U) → 4 ≤ finrank K U)
    (hp : ∀ i, ∀ U : Submodule K (Quad K), x ∈ U → y ∈ U →
      a i ∈ U → b i ∈ U → 3 ≤ finrank K U)
    (W : Submodule K (Six K)) (hW : finrank K W ≤ 2)
    (hw : wedge x y ∈ W) (hv : ∀ i, wedge (a i) (b i) ∈ W) : False := by
  have hn (i : Row) (s : K) : s • wedge x y ≠ wedge (a i) (b i) := by
    intro eq
    have hm := wedge_mem_of_smul (hab i) eq (span K {x,y}) left_span right_span
    have hl := hp i _ left_span right_span hm.1 hm.2
    have hu := rank_pair_le (K:=K) x y
    omega
  have heq := span_eq_of_rank_two hW hw (hv 0) (pair_indep hxy (hn 0))
  have lin (i : Row) : ∃ s t : K, s • wedge x y + t • wedge (a 0) (b 0) =
      wedge (a i) (b i) := by
    apply mem_span_pair.1
    rw [heq]
    exact hv i
  have hd : form4 x y (a 0) (b 0) ≠ 0 := by
    let u : Row → Quad K := ![x,y,a 0,b 0]
    let P := span K (range u)
    have hu (i : Row) : u i ∈ P := subset_span (mem_range_self i)
    have hl := h4 P (hu 0) (by
      intro i
      obtain ⟨s,t,hst⟩ := lin i
      exact (wedge_mem (hab i) hst P (hu 0) (hu 1) (hu 2) (hu 3)).1)
    have ht : P = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm P.finrank_le
      (by simpa [Quad, Row] using hl))
    have hi : LinearIndependent K (Matrix.of u).row :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (b:=u)
        (le_of_eq ht.symm) (by simp [Quad,Row])
    exact (Matrix.isUnit_iff_isUnit_det _ |>.1
      (Matrix.linearIndependent_rows_iff_isUnit.1 hi)).ne_zero
  have hl := h3 (span K {a 0,b 0}) (by
    intro i
    obtain ⟨s,t,hst⟩ := lin i
    rcases wedge_pencil hd hst with rfl | rfl
    · rw [zero_smul,zero_add] at hst
      exact (wedge_mem_of_smul (hab i) hst _ left_span right_span).1
    · rw [zero_smul,add_zero] at hst
      exact (hn i s hst).elim)
  have hu := rank_pair_le (K:=K) (a 0) (b 0)
  omega

end Rota.Field5.GP
