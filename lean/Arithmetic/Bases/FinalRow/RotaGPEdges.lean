import Arithmetic.Bases.FinalRow.RotaGPStar

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

lemma edge_add_left (F : Cub → Vec K) (x y z : Vec K) :
    edge F (x+y) z = edge F x z + edge F y z := by
  ext
  simp [edge,dotProduct_add]
  ring

lemma edge_add_right (F : Cub → Vec K) (x y z : Vec K) :
    edge F x (y+z) = edge F x y + edge F x z := by
  ext
  simp [edge,dotProduct_add]
  ring

lemma edge_span {ι : Type*} (F : Cub → Vec K) (T : ι → Vec K)
    (P : Submodule K (Cub → K)) (hin : ∀ i j, edge F (T i) (T j) ∈ P)
    {u v : Vec K} (hu : u ∈ span K (range T)) (hv : v ∈ span K (range T)) :
    edge F u v ∈ P := by
  refine Submodule.span_induction₂ (p:=fun x y _ _ ↦ edge F x y ∈ P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact hin i j
  · intro y _
    have he : edge F 0 y = 0 := by ext; simp [edge]
    rw [he]
    exact zero_mem P
  · intro x _
    have he : edge F x 0 = 0 := by ext; simp [edge]
    rw [he]
    exact zero_mem P
  · intro x y z _ _ _ hx hy
    rw [edge_add_left]
    exact P.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [edge_add_right]
    exact P.add_mem hy hz
  · intro r x y _ _ hx
    rw [edge_smul_left]
    exact P.smul_mem _ hx
  · intro r x y _ _ hy
    rw [edge_smul_right]
    exact P.smul_mem _ hy

lemma edges_le {ι : Type*} {F : Cub → Vec K} {w : Vec K} (T : ι → Vec K)
    (P : Submodule K (Cub → K)) (hin : ∀ i j, edge F (T i) (T j) ∈ P)
    (hc : ∀ v, w ⬝ᵥ v = 0 → v ∈ span K (range T)) :
    edges F w ≤ P := by
  apply span_le.2
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact edge_span F T P hin (hc u hu) (hc v hv)

lemma star_span {d w : Vec K} {T : Row → Vec K}
    (h : LinearIndependent K (star d T)) (hd : w ⬝ᵥ d ≠ 0) (hz : ∀ i, w ⬝ᵥ T i = 0) :
    ∀ v, w ⬝ᵥ v = 0 → v ∈ span K (range T) := by
  intro v hv
  have hm : v ∈ span K (range (star d T)) := by
    rw [h.span_eq_top_of_card_eq_finrank (by simp [Vec,Idx])]
    exact mem_top
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).1 hm
  rw [Fin.sum_univ_succ] at hc
  change c 0 • d + ∑ i : Row, c i.succ • T i = v at hc
  rw [← hc,dotProduct_add,dotProduct_smul,dotProduct_sum] at hv
  have hc0 : c 0 = 0 := by simpa [dotProduct_smul,hz,hd] using hv
  rw [hc0,zero_smul,zero_add] at hc
  exact (mem_span_range_iff_exists_fun K).2 ⟨fun i ↦ c i.succ,hc⟩

end Rota.Field5.GP
