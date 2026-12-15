import Arithmetic.Bases.Triangles.RotaTriangleSquare
import Arithmetic.Bases.Triangles.RotaTriangleRef

/-! # The reference group table is a Latin square -/

namespace Rota.Triangle

variable {G : Type*} [Group G]

lemma ref_mem (i : Fin 3) (x y : G) : ref i x y ∈ reference := latin_ref i x y

lemma reference_square : Square (reference (G:=G)) := by
  intro i x y
  refine ⟨ref i x y, ⟨ref_mem i x y, ref_fst i x y, ref_snd i x y⟩, ?_⟩
  rintro t ⟨ht, rfl, rfl⟩
  exact (ref_eq t ht i).symm

end Rota.Triangle
