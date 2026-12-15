import Arithmetic.Foundations.Coordinates.Alg12
import Arithmetic.Foundations.Coordinates.Pairwise24

/-!
# Boolean observations and exact readers

For binary answers the fixed points of completion by pairs are the
majority-closed relations. We include diagonal pairs, so the criterion also
applies to a single reader. No finiteness assumption on the inputs is needed.
-/

namespace Maps18

variable {ι X : Type*} [Fintype ι] [Nonempty ι] (a : ι → X → Bool)

/-- The two-coordinate test for Boolean relations, in the notation of readers. -/
theorem majority_iff_fixed :
    PairExtension.Closed (Set.range (fun x i => a i x)) ↔
      {y | Compatible a y} = Set.range (fun x i => a i x) := by
  rw [PairExtension.closed_iff]
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      apply h y
      intro i j
      obtain ⟨x, hi, hj⟩ := hy i j
      exact ⟨fun k => a k x, ⟨x, rfl⟩, hi.symm, hj.symm⟩
    · rintro ⟨x, rfl⟩ i j
      exact ⟨x, rfl, rfl⟩
  · intro e y hy
    change y ∈ Set.range (fun x i => a i x)
    rw [← e]
    intro i j
    obtain ⟨z, ⟨x, rfl⟩, hi, hj⟩ := hy i j
    exact ⟨x, hi.symm, hj.symm⟩

/-- Applying the fixed-point criterion to the completed relation itself
recovers its majority closure from the idempotence of completion. -/
theorem majority_completion : PairExtension.Closed (Compatible a) := by
  have e : {y | Compatible (coordinate a) y} = Set.range (fun z i => coordinate a i z) := by
    ext y
    constructor
    · exact fun h => ⟨⟨y, (compatible_iff a y).mp h⟩, rfl⟩
    · rintro ⟨z, rfl⟩ i j
      exact ⟨z, rfl, rfl⟩
  have h := (majority_iff_fixed (coordinate a)).mpr e
  rw [← e] at h
  simpa only [compatible_iff, Set.setOf_mem_eq] using h

end Maps18
