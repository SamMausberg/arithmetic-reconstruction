import Arithmetic.Bases.FinalRow.RotaGPFirst
import Arithmetic.Bases.FinalRow.RotaGPColumns
import Arithmetic.Bases.FinalRow.RotaGPPairing
import Arithmetic.Bases.FinalRow.RotaGPNeighbors
import Arithmetic.Bases.FinalRow.RotaGPCorrection

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! The two blocks can be arranged with independent column normals. -/

set_option maxRecDepth 6000

theorem blocks {a : Row → Bool → Vec K} {m : Row → Fin 3 → Vec K}
    (ha : General a) (h : General m) :
    ∃ (s : Cub) (t : Tri) (u : Cub),
      box (normals a s) (normals a (opp s))
        (normals (residual m t) u) (normals (residual m t) (opp u)) (normals m t) ≠ 0 := by
  by_contra! hn
  let F := normals a
  let w := normals m
  have h5 : 5 ≤ finrank K (edges F 0) := first_bound ha ha.pattern
  have hp : Pattern m w := h.pattern
  have hnz (t : Tri) (i : Row) (b : Bool) : w t ⬝ᵥ residual m t i b ≠ 0 :=
    hp.nz (rest_ne _ _)
  have hbound (t : Tri) (ht : ¬ HasLine (residual m t)) :
      finrank K (edges F (w t)) ≤ 3 :=
    projection_bound (h.star t 0 _ (rest_ne _ true)) (hnz t 0 true)
      (fun _ ↦ hp.zero rfl) (hnz t) (h.residual t) (h.residual t).pattern ht
      (fun s u ↦ hn s t u)
  obtain ⟨t,ht⟩ : ∃ t, ¬ HasLine (residual m t) := by
    obtain ⟨b,_,hb⟩ := neighbors h (fun _ ↦ 0) 0 0
    exact ⟨_,hb⟩
  choose c hne hc using fun i ↦ neighbors h t i (t i)
  let t₁ (i : Row) := Function.update t i (c i)
  apply star_conflict h5 (fun i ↦ m i (t i)) (w t) (fun i ↦ w (t₁ i)) _ _ _
    (hbound t ht) (fun i ↦ hbound _ (hc i))
  · intro i j hij
    obtain ⟨b,hb,hu⟩ := neighbors h (t₁ i) j (t j)
    refine ⟨_,hbound _ hu, hp.nz ?_,hp.nz ?_⟩
    · simpa [t₁,Function.update_of_ne hij] using hne i
    · simpa using hb
  · exact fun eq ↦ hnz t 0 true (by rw [eq,zero_dotProduct])
  · exact fun _ ↦ hp.zero rfl
  · intro i j
    rw [hp]
    by_cases he : i = j
    · subst j
      simp [t₁,hne i]
    · simp [t₁,Function.update_of_ne (Ne.symm he),he]

end Rota.Field5.GP
