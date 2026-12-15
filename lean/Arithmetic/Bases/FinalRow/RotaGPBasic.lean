import Arithmetic.Bases.FinalRow.RotaGPDef

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

lemma dot_zero_of_basis {f : Idx → Vec K} (hf : LinearIndependent K f)
    {z : Vec K} (hz : ∀ i, z ⬝ᵥ f i = 0) : z = 0 := by
  have h : LinearIndependent K (Matrix.of f).row := hf
  have h' := (Matrix.mulVec_injective_iff (M := Matrix.of f)).2
    (Matrix.linearIndependent_cols_iff_isUnit.2 (Matrix.linearIndependent_rows_iff_isUnit.1 h))
  apply h'
  rw [Matrix.mulVec_zero]
  ext i
  change f i ⬝ᵥ z = 0
  rw [dotProduct_comm]
  exact hz i

lemma General.annihilate {β : Type*} {m : Row → β → Vec K} (h : General m)
    (u : Idx → Row × β) (hu : Function.Injective u)
    {z : Vec K} (hz : ∀ i, z ⬝ᵥ m (u i).1 (u i).2 = 0) : z = 0 :=
  dot_zero_of_basis (h u hu) hz

lemma General.restrict {β γ : Type*} {m : Row → β → Vec K} (h : General m)
    (t : Row → γ → β) (ht : ∀ i, Function.Injective (t i)) :
    General (fun i j ↦ m i (t i j)) := by
  intro u hu
  refine h (fun j ↦ ((u j).1, t (u j).1 (u j).2)) ?_
  intro i j h'
  apply hu
  obtain ⟨a, b⟩ := Prod.mk.inj h'
  rw [a] at b
  exact Prod.ext a (ht _ b)

lemma General.residual {m : Row → Fin 3 → Vec K} (h : General m) (t : Tri) :
    General (residual m t) :=
  h.restrict (fun i ↦ rest (t i)) (fun _ ↦ rest_inj _)

lemma Pattern.zero {β : Type*} {m : Row → β → Vec K} {F : (Row → β) → Vec K}
    (p : Pattern m F) {s i b} (h : s i = b) : F s ⬝ᵥ m i b = 0 :=
  (p s i b).2 h

lemma Pattern.nz {β : Type*} {m : Row → β → Vec K} {F : (Row → β) → Vec K}
    (p : Pattern m F) {s i b} (h : s i ≠ b) : F s ⬝ᵥ m i b ≠ 0 :=
  mt (p s i b).1 h

lemma edge_mem (F : Cub → Vec K) (u v : Vec K) :
    edge F u v ∈ edges F 0 :=
  subset_span ⟨u, v, zero_dotProduct _, zero_dotProduct _, rfl⟩

lemma edge_mem_of_dot {F : Cub → Vec K} {w u v : Vec K}
    (hu : w ⬝ᵥ u = 0) (hv : w ⬝ᵥ v = 0) : edge F u v ∈ edges F w :=
  subset_span ⟨u, v, hu, hv, rfl⟩

@[simp] lemma edge_self (F : Cub → Vec K) (u : Vec K) : edge F u u = 0 := by
  ext
  simp [edge]

lemma edge_swap (F : Cub → Vec K) (u v : Vec K) : edge F v u = -edge F u v := by
  ext
  simp [edge]

lemma edge_smul_left (F : Cub → Vec K) (r : K) (u v : Vec K) :
    edge F (r • u) v = r • edge F u v := by
  ext
  simp [edge, dotProduct_smul]
  ring

lemma edge_smul_right (F : Cub → Vec K) (r : K) (u v : Vec K) :
    edge F u (r • v) = r • edge F u v := by
  ext
  simp [edge, dotProduct_smul]
  ring

lemma edge_sub_right (F : Cub → Vec K) (u v w : Vec K) :
    edge F u (v - w) = edge F u v - edge F u w := by
  ext
  simp [edge, dotProduct_sub]
  ring

end Rota.Field5.GP
