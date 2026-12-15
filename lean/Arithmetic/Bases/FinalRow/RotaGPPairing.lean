import Arithmetic.Bases.FinalRow.RotaGPProjection
import Arithmetic.Bases.FinalRow.RotaGPTransversal

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

def pairing (F : Cub → Vec K) (T : Row → Vec K) : Six K →ₗ[K] (Cub → K) where
  toFun z := z 0 • edge F (T 2) (T 3) +
    z 1 • edge F (T 3) (T 1) +
    z 2 • edge F (T 1) (T 2) +
    z 3 • edge F (T 0) (T 1) +
    z 4 • edge F (T 0) (T 2) +
    z 5 • edge F (T 0) (T 3)
  map_add' z t := by
    ext
    simp
    ring
  map_smul' c z := by
    ext
    simp
    ring

lemma pairing_eval (F : Cub → Vec K) (T : Row → Vec K) (a b : Quad K) (s : Cub) :
    pairing F T (wedge a b) s =
      form4 (project T (F s)) (project T (F (opp s))) a b := by
  rw [form4_eq]
  simp only [mix,pairing,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,edge]
  change
    wedge a b 0 * (F s ⬝ᵥ T 2 * (F (opp s) ⬝ᵥ T 3) -
      F s ⬝ᵥ T 3 * (F (opp s) ⬝ᵥ T 2)) +
    wedge a b 1 * (F s ⬝ᵥ T 3 * (F (opp s) ⬝ᵥ T 1) -
      F s ⬝ᵥ T 1 * (F (opp s) ⬝ᵥ T 3)) +
    wedge a b 2 * (F s ⬝ᵥ T 1 * (F (opp s) ⬝ᵥ T 2) -
      F s ⬝ᵥ T 2 * (F (opp s) ⬝ᵥ T 1)) +
    wedge a b 3 * (F s ⬝ᵥ T 0 * (F (opp s) ⬝ᵥ T 1) -
      F s ⬝ᵥ T 1 * (F (opp s) ⬝ᵥ T 0)) +
    wedge a b 4 * (F s ⬝ᵥ T 0 * (F (opp s) ⬝ᵥ T 2) -
      F s ⬝ᵥ T 2 * (F (opp s) ⬝ᵥ T 0)) +
    wedge a b 5 * (F s ⬝ᵥ T 0 * (F (opp s) ⬝ᵥ T 3) -
      F s ⬝ᵥ T 3 * (F (opp s) ⬝ᵥ T 0)) =
    (F s ⬝ᵥ T 0 * (F (opp s) ⬝ᵥ T 1) -
      F (opp s) ⬝ᵥ T 0 * (F s ⬝ᵥ T 1)) * wedge a b 3 +
    (F s ⬝ᵥ T 0 * (F (opp s) ⬝ᵥ T 2) -
      F (opp s) ⬝ᵥ T 0 * (F s ⬝ᵥ T 2)) * wedge a b 4 +
    (F s ⬝ᵥ T 0 * (F (opp s) ⬝ᵥ T 3) -
      F (opp s) ⬝ᵥ T 0 * (F s ⬝ᵥ T 3)) * wedge a b 5 +
    (F s ⬝ᵥ T 2 * (F (opp s) ⬝ᵥ T 3) -
      F (opp s) ⬝ᵥ T 2 * (F s ⬝ᵥ T 3)) * wedge a b 0 +
    (F s ⬝ᵥ T 3 * (F (opp s) ⬝ᵥ T 1) -
      F (opp s) ⬝ᵥ T 3 * (F s ⬝ᵥ T 1)) * wedge a b 1 +
    (F s ⬝ᵥ T 1 * (F (opp s) ⬝ᵥ T 2) -
      F (opp s) ⬝ᵥ T 1 * (F s ⬝ᵥ T 2)) * wedge a b 2
  ring

private def dualKey : Fin 6 → Row × Row := ![(2,3),(3,1),(1,2),(0,1),(0,2),(0,3)]

private lemma all_dual_keys : ∀ i j, i = j ∨
    (∃ k, dualKey k = (i,j)) ∨ (∃ k, dualKey k = (j,i)) := by decide +kernel

private lemma single_pairing (F : Cub → Vec K) (T : Row → Vec K) (k : Fin 6) :
    pairing F T (Pi.single k 1) =
      edge F (T (dualKey k).1) (T (dualKey k).2) := by
  fin_cases k <;> simp [pairing,dualKey]

lemma pairing_range (F : Cub → Vec K) (T : Row → Vec K) (i j : Row) :
    edge F (T i) (T j) ∈ LinearMap.range (pairing F T) := by
  rcases all_dual_keys i j with rfl | ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [edge_self]; exact zero_mem _
  · exact ⟨Pi.single k 1, by rw [single_pairing,hk]⟩
  · exact ⟨-(Pi.single k 1), by rw [map_neg,single_pairing,hk]; exact (edge_swap _ _ _).symm⟩

lemma projection_bound {F G : Cub → Vec K} {m : Row → Bool → Vec K}
    {T : Row → Vec K} {d w : Vec K}
    (h : LinearIndependent K (star d T)) (hd : w ⬝ᵥ d ≠ 0)
    (hz : ∀ i, w ⬝ᵥ T i = 0) (hw : ∀ i b, w ⬝ᵥ m i b ≠ 0)
    (hg : General m) (p : Pattern m G) (hl : ¬ HasLine m)
    (hn : ∀ s t, box (F s) (F (opp s)) (G t) (G (opp t)) w = 0) :
    finrank K (edges F w) ≤ 3 := by
  have hw' : w ≠ 0 := fun he ↦ hd (by rw [he,zero_dotProduct])
  have hk : 3 ≤ finrank K (LinearMap.ker (pairing F T)) := by
    by_contra! hlt
    apply hl
    apply transversal_of_projection hg p hw (project_kernel h hd hz)
      (LinearMap.ker (pairing F T)) (by omega)
    intro t
    apply LinearMap.mem_ker.2
    ext s
    rw [pairing_eval]
    exact projected_det hw' hz (hn s t)
  have hr := LinearMap.finrank_range_add_finrank_ker (pairing F T)
  have h6 : finrank K (Six K) = 6 := by simp [Six]
  have hu := Submodule.finrank_mono
    (edges_le T _ (pairing_range F T) (star_span h hd hz))
  omega

end Rota.Field5.GP
