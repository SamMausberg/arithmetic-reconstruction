import Arithmetic.Rank.Decidability.RankSigmaHierarchy
import Arithmetic.Rank.Decidability.RankSigmaSearch

/-!
A single uniform family of explicit polynomial matrices whose finite
attainment problem is complete at the second arithmetical level over
every field. The family is obtained from a fixed box by adding an input
chain of length e+1. Its values have a computable prefix error bound.
-/
namespace RankUniversal
noncomputable section

def Attains {ι σ τ K : Type*} [Field K] [Fintype τ] (F : Matrix σ τ (NCPoly.Expr ι)) :=
  ∃ w, IsLeast (NCPoly.costs K F) w

namespace Box

def Universal (b : Box Unit) := ∀ e, b.Silent e ↔ NonTotal e

theorem exists_universal : ∃ b : Box Unit, b.Universal := by
  obtain ⟨b,h⟩ := Search.program Search.universal Search.universal_prim
  exact ⟨b,fun e => (h e).trans (Search.universal_iff e)⟩

variable {b : Box Unit}

theorem Universal.attainment_iff (h : b.Universal) (K : Type*) [Field K] (e : ℕ) :
    Attains (K := K) (b.problem e) ↔ NonTotal e :=
  (b.attainment e K).trans (h e)

theorem Universal.complete (h : b.Universal) (K : Type*) [Field K] :
    CompleteTwo (fun e => Attains (K := K) (b.problem e)) := by
  have he : (fun e => Attains (K := K) (b.problem e)) = NonTotal :=
    funext (fun e => propext (h.attainment_iff K e))
  rw [he]
  exact nonTotal_complete

theorem Universal.dichotomy (h : b.Universal) (K : Type*) [Field K] (e : ℕ) :
    IsGLB (NCPoly.costs K (b.problem e)) (1-(b.closed e).slow.value) ∧
    (NonTotal e → Attains (K := K) (b.problem e)) ∧
    (¬NonTotal e → Transcendental ℤ (1-(b.closed e).slow.value) ∧
      ¬Attains (K := K) (b.problem e)) := by
  refine ⟨(b.closed e).slow.glb K,(h.attainment_iff K e).mpr,fun hn =>
    ⟨(b.closed e).slow.complement_transcendental (b.closed e).slow_sparse ?_,
      mt (h.attainment_iff K e).mp hn⟩⟩
  rw [(b.closed e).slow_quiet,b.closed_quiet,h e]
  exact hn

theorem complete_family :
    ∃ b : Box Unit, ∀ (K : Type*) [Field K],
      CompleteTwo (fun e => Attains (K := K) (b.problem e)) ∧
      ¬ComputablePred (fun e => Attains (K := K) (b.problem e)) := by
  obtain ⟨b,hb⟩ := exists_universal
  exact ⟨b,fun K _ => ⟨hb.complete K,(hb.complete K).undecidable⟩⟩

end Box
end
end RankUniversal
