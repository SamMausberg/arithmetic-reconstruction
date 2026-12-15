import Arithmetic.Bases.Exceptional.RotaBlockThree
import Arithmetic.Bases.FinalRow.RotaFieldFive

/-! The universal four-row calculation supplies a size-five mask. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

open Field5
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem pair_mask (p q : Perm) (hne : ∀ i, p i ≠ q i) :
    Mask (fun i => ({p i,q i} : Set Idx)ᶜ) 3 := by
  constructor
  · intro i
    exact complement_size (ncard_pair (hne i)) (by decide)
  intro j
  have heq : {i | j ∈ ({p i,q i} : Set Idx)ᶜ} = ({p.symm j,q.symm j} : Set Idx)ᶜ := by
    ext i
    simp only [mem_setOf_eq,mem_compl_iff,mem_insert_iff,mem_singleton_iff,Equiv.eq_symm_apply]
    simp only [eq_comm]
  rw [heq]
  have h : p.symm j ≠ q.symm j := by
    intro h
    apply hne (p.symm j)
    rw [p.apply_symm_apply,h,q.apply_symm_apply]
  exact complement_size (ncard_pair h) (by decide)

lemma coord_eval (v : Idx → K) (i : Idx) : column 1 i ⬝ᵥ v = v i := by
  simp [column_one,dotProduct,coord,ite_mul]

theorem rank_five : Case (Fin 5) K twoKnown := by
  apply build
  intro X Y hx hy
  obtain ⟨p,q,s,t,hh⟩ := Field5.universal_prefix hx hy
  have hc (Z : Mat K) (hz : Z.det ≠ 0) : ∃ u : Perm, ∀ i,
      box (column 1 (p i)) (column 1 (q i)) (column X (s i))
        (column Y (t i)) (column Z (u i)) ≠ 0 := by
    have h : (trial 1 1 X Y p q s t * Z).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hh hz
    obtain ⟨u,hu⟩ := entry_perm _ h
    exact ⟨u,fun i => by simpa only [trial_mul] using hu i⟩
  obtain ⟨u,hu⟩ := hc 1 (by simp)
  have hne (i : Idx) : p i ≠ q i := by
    intro he
    apply hu i
    rw [he]
    exact Matrix.det_zero_of_row_eq (i := (0 : Idx)) (j := 1) (by decide) rfl
  refine ⟨_,s,t,pair_mask p q hne,?_⟩
  intro Z hz
  obtain ⟨w,hw⟩ := hc Z hz
  refine ⟨w,?_⟩
  intro i v hv h1 h2 h3
  apply det_kernel (hw i)
  intro a
  fin_cases a
  · exact (coord_eval _ _).trans (hv (p i) (by simp))
  · exact (coord_eval _ _).trans (hv (q i) (by simp))
  · exact h1
  · exact h2
  exact h3

end Rota.Block
