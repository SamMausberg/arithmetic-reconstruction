import Arithmetic.Arrangements.Orbits.OrbitRelation

/-! Vertexwise vector-space splittings of a short exact sequence. -/
noncomputable section
namespace Orbit
open Virtual LinearMap
variable {K : Type} [Field K]
variable {U V W : Type}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Short.duals {s : U →ₗ[K] V} {j : V →ₗ[K] W} (h : Short s j) :
    ∃ (l : V →ₗ[K] U) (t : W →ₗ[K] V),
      l ∘ₗ s = LinearMap.id ∧ j ∘ₗ t = LinearMap.id ∧ j ∘ₗ s = 0 ∧
      l ∘ₗ t = 0 ∧ s ∘ₗ l + t ∘ₗ j = LinearMap.id := by
  obtain ⟨p,hp⟩ := s.exists_leftInverse_of_injective (ker_eq_bot.mpr h.inj)
  obtain ⟨t,ht⟩ := j.exists_rightInverse_of_surjective (range_eq_top.mpr h.onto)
  have hps (u : U) : p (s u) = u := LinearMap.congr_fun hp u
  have hjt (w : W) : j (t w) = w := LinearMap.congr_fun ht w
  have hjs (u : U) : j (s u) = 0 := (h.middle (s u)).mpr ⟨u,rfl⟩
  let l := p ∘ₗ (LinearMap.id - t ∘ₗ j)
  refine ⟨l,t,?_,ht,?_,?_,?_⟩
  · ext u; simp [l,hjs,hps]
  · ext u; exact hjs u
  · ext w; simp [l,hjt]
  · apply LinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := (h.middle (v-t (j v))).mp (by rw [map_sub,hjt,sub_self])
    change s (p (v - t (j v))) + t (j v) = v
    rw [←hu,hps,hu,sub_add_cancel]

variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

theorem Short.matrices {s : (I → K) →ₗ[K] J → K} {j : (J → K) →ₗ[K] L → K}
    (h : Short s j) :
    ∃ X : Split I J L K, X.s = toMatrix' s ∧ X.j = toMatrix' j := by
  obtain ⟨l,t,hl,hj,hjs,hlt,ha⟩ := h.duals
  refine ⟨⟨toMatrix' s,toMatrix' l,toMatrix' j,toMatrix' t,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · rw [←toMatrix'_comp,hl,toMatrix'_id]
  · rw [←toMatrix'_comp,hj,toMatrix'_id]
  · rw [←toMatrix'_comp,hjs,map_zero]
  · rw [←toMatrix'_comp,hlt,map_zero]
  · rw [←toMatrix'_comp,←toMatrix'_comp,←map_add,ha,toMatrix'_id]

end Orbit
