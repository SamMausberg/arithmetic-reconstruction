import Arithmetic.Arrangements.Curves.ElmList
import Arithmetic.Arrangements.Curves.ElmMatrix
import Arithmetic.Arrangements.Curves.ElmMordell

/-! A sum of the small comparisons admits a common summand exactly
when the sum of the points vanishes. -/
noncomputable section
namespace Elm.Shorter
open Orbit Affine Volume
variable {K : Type} [Field K] [Cubic K] [DecidableEq K] [Infinite (Pt K)]

theorem block_ties (l : List (Dot K)) (hl : ∀ p ∈ l, p.y ≠ 0) (W : Rep K) :
    EqualTests (source l W) (copiesWith (B K) W l.length) (var K) := by
  intro V _ _ _ _ _
  change h (source l W) (test K V) = h (copiesWith (B K) W l.length) (test K V)
  induction l with
  | nil => rfl
  | cons p l ih =>
    change h ((A p).both (source l W)) (test K V) =
      h ((B K).both (copiesWith (B K) W l.length)) (test K V)
    have hp := hl p List.mem_cons_self
    rw [h_both _ (A p) (source l W),h_both _ (B K) (copiesWith (B K) W l.length),ih (fun q hq => hl q (List.mem_cons_of_mem p hq)),
      tie V hp (ordered hp) (ordered (by rw [flip_y]; exact neg_ne_zero.mpr hp))]

theorem list_criterion (l : List (Dot K)) (hl : ∀ p ∈ l, p.y ≠ 0) :
    Pre (many l) (l.length • cl (B K)) ↔ total l = 0 := by
  refine ⟨fun h => ?_,closed_path l hl⟩
  haveI := affine K
  let Z := Rep.empty K
  have hz : cl Z = 0 := rfl
  have hp : Pre (1 • cl (source l Z)) (1 • cl (copiesWith (B K) Z l.length)) := by
    rwa [one_smul,one_smul,copies_cl,source_cl,hz,add_zero,add_zero]
  obtain ⟨W,⟨e⟩⟩ := balance (var K) 1 (block_ties l hl Z) hp
  have hi : (source l W).Iso (copiesWith (source l Z) W 1) := by
    rw [←cl_eq,copies_cl,one_smul,source_cl,source_cl,hz,add_zero]
  have hj : (copiesWith (B K) W l.length).Iso (copiesWith (copiesWith (B K) Z l.length) W 1) := by
    rw [←cl_eq,copies_cl,copies_cl,one_smul,copies_cl,hz,add_zero]
  haveI := finite_sections W
  obtain ⟨n,I,hI,hw⟩ := Volume.choose (R K) (Sections W)
  obtain ⟨i⟩ := by_iso (family K (R K) (R K)) hi
  obtain ⟨j⟩ := by_iso (family K (R K) (R K)) hj
  have hn : mass l * I ≠ ⊥ := mul_ne_zero (mass_ne l) hI
  obtain ⟨a,b,ha,hb,he⟩ := Volume.scale
    (((trivialize hw l.length).iso j).iso e.symm) ((over l hl hw).iso i) hn
  exact cancel_list hI ha hb he

end Elm.Shorter

namespace Elm.Mordell
attribute [local instance] model

theorem concrete (K : Type) [Field K] [CharZero K] :
    ∃ P Q : Fin 3 → Matrix (Fin 14) (Fin 8) K,
    RankHom.Order P Q ∧ RankHom.Pencils P Q ∧ ¬ Orbit.Geometric P Q :=
  matrices (endless K)

end Elm.Mordell
