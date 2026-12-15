import Arithmetic.Bases.FinalRow.RotaGPEdges
import Arithmetic.Bases.FinalRow.RotaGPCross

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

def project (T : Row → Vec K) : Vec K →ₗ[K] Quad K where
  toFun x i := x ⬝ᵥ T i
  map_add' x y := funext fun _ ↦ add_dotProduct x y _
  map_smul' r x := funext fun _ ↦ smul_dotProduct r x _

lemma project_kernel {T : Row → Vec K} {w d : Vec K}
    (hb : LinearIndependent K (star d T))
    (hd : w ⬝ᵥ d ≠ 0) (hz : ∀ i, w ⬝ᵥ T i = 0) :
    LinearMap.ker (project T) = span K {w} := by
  apply le_antisymm
  · intro z he
    have he' (i : Row) : z ⬝ᵥ T i = 0 := congrFun (LinearMap.mem_ker.1 he) i
    rw [mem_span_singleton]
    refine ⟨(w ⬝ᵥ d)⁻¹ * (z ⬝ᵥ d), ?_⟩
    apply sub_eq_zero.mp
    apply dot_zero_of_basis hb
    refine Fin.cases ?_ (fun i ↦ ?_)
    · change (_ • w - z) ⬝ᵥ d = 0
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_right_comm,inv_mul_cancel₀ hd,
        one_mul,sub_self]
    · change (_ • w - z) ⬝ᵥ T i = 0
      rw [sub_dotProduct,smul_dotProduct,hz,he',smul_zero,sub_self]
  · apply (span_singleton_le_iff_mem _ _).2
    exact LinearMap.mem_ker.2 (funext hz)

set_option maxRecDepth 4000 in
lemma projected_det {T : Row → Vec K} {w : Vec K}
    (hw : w ≠ 0) (hz : ∀ i, w ⬝ᵥ T i = 0)
    {x y a b : Vec K} (h : box x y a b w = 0) :
    form4 (project T x) (project T y) (project T a) (project T b) = 0 := by
  by_contra hn
  let u : Row → Quad K := ![project T x,project T y,project T a,project T b]
  have hi : LinearIndependent K u :=
    (Matrix.linearIndependent_rows_iff_isUnit (A:=Matrix.of u)).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hn))
  have h5 : LinearIndependent K ![x,y,a,b,w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_five] at hc
    change c 0 • x + c 1 • y + c 2 • a + c 3 • b + c 4 • w = 0 at hc
    have hc' := congrArg (project T) hc
    have hm : project T w = 0 := funext hz
    have eq : ∑ i : Row, c i.castSucc • u i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [map_add,map_smul,hm,smul_zero,add_zero,map_zero] at hc'
      exact hc'
    have hh := Fintype.linearIndependent_iff.1 hi _ eq
    have h₀ : c 0 = 0 := hh 0
    have h₁ : c 1 = 0 := hh 1
    have h₂ : c 2 = 0 := hh 2
    have h₃ : c 3 = 0 := hh 3
    simp only [h₀,h₁,h₂,h₃,zero_smul,zero_add] at hc
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact (smul_eq_zero.mp hc).resolve_right hw
  have hu := (Matrix.linearIndependent_rows_iff_isUnit
    (A:=Matrix.of ![x,y,a,b,w])).1 h5
  unfold box at h
  exact (Matrix.isUnit_iff_isUnit_det (Matrix.of ![x,y,a,b,w]) |>.1 hu).ne_zero h

end Rota.Field5.GP
