import Arithmetic.Bases.FinalRow.RotaGPStar
import Arithmetic.Bases.FinalRow.RotaFieldCBox

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! General position gives the required zero pattern of column normals. -/

variable {β : Type*} {m : Row → β → Vec K}

lemma General.star (h : General m) (s : Row → β) (i : Row) (b : β) (hb : s i ≠ b) :
    LinearIndependent K (GP.star (m i b) (fun j ↦ m j (s j))) := by
  let u : Idx → Row × β := Fin.cons (i,b) (fun j : Row ↦ (j,s j))
  have hu : Function.Injective u := by
    intro x
    refine Fin.cases ?_ (fun j ↦ ?_) x
    · intro y
      refine Fin.cases (fun _ ↦ rfl) (fun l hl ↦ ?_) y
      have e : (i,b) = (l,s l) := hl
      obtain ⟨rfl,e'⟩ := Prod.mk.inj e
      exact (hb e'.symm).elim
    · intro y
      refine Fin.cases (fun he ↦ ?_) (fun l hl ↦ ?_) y
      · have e : (i,b) = (j,s j) := he.symm
        obtain ⟨rfl,e'⟩ := Prod.mk.inj e
        exact (hb e'.symm).elim
      · exact congrArg Fin.succ (Prod.mk.inj (show (j,s j) = (l,s l) from hl)).1
  convert h u hu using 1
  funext a
  fin_cases a <;> rfl

set_option maxRecDepth 6000
lemma star_box {d : Vec K} {T : Row → Vec K} (h : LinearIndependent K (star d T)) :
    box (T 0) (T 1) (T 2) (T 3) d ≠ 0 := by
  let u : Idx → Idx := ![1,2,3,4,0]
  let M := Matrix.of ![T 0,T 1,T 2,T 3,d]
  have hi : LinearIndependent K M.row := by
    convert h.comp u (by decide +kernel) using 1
    funext i
    fin_cases i <;> rfl
  change M.det ≠ 0
  exact ((Matrix.isUnit_iff_isUnit_det M).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hi)).ne_zero

lemma normal_dot (T : Row → Vec K) (d : Vec K) :
    normal T ⬝ᵥ d = box (T 0) (T 1) (T 2) (T 3) d :=
  (box_resolve _ _ _ _ _).symm

lemma normal_kills (T : Row → Vec K) (i : Row) : normal T ⬝ᵥ T i = 0 := by
  let M : Mat K := Matrix.of ![T 0,T 1,T 2,T 3,T i]
  have hn : i.castSucc ≠ (4 : Idx) := by fin_cases i <;> decide
  have hr : M i.castSucc = M 4 := by fin_cases i <;> rfl
  exact (normal_dot T _).trans (Matrix.det_zero_of_row_eq (M:=M) hn hr)

lemma General.pattern (h : General m) : Pattern m (normals m) := by
  intro s i b
  constructor
  · intro he
    by_contra hn
    apply star_box (h.star s i b hn)
    exact (normal_dot (fun j ↦ m j (s j)) _).symm.trans he
  · rintro rfl
    exact normal_kills (fun j ↦ m j (s j)) i

end Rota.Field5.GP
