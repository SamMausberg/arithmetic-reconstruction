import Arithmetic.Bases.Exceptional.RotaBlockThree
import Arithmetic.Bases.FinalRow.RotaFourDef

/-! Transport a universal rank-four prefix to the block interface. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

open Field4
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem single_mask (p : Perm) :
    Mask (fun i => ({p i} : Set Idx)ᶜ) 3 := by
  constructor
  · intro i
    exact complement_size (ncard_singleton _) (by decide)
  intro j
  have heq : {i | j ∈ ({p i} : Set Idx)ᶜ} = ({p.symm j} : Set Idx)ᶜ := by
    ext i
    simp only [mem_setOf_eq,mem_compl_iff,mem_singleton_iff,Equiv.eq_symm_apply,eq_comm]
  rw [heq]
  exact complement_size (ncard_singleton _) (by decide)

lemma four_eval (v : Idx → K) (i : Idx) : column 1 i ⬝ᵥ v = v i := by
  simp [column_one,dotProduct,coord,ite_mul]

lemma four_expand (a b c v : Vec K) : box a b c v = ∑ j, box a b c (coord j) * v j := by
  let A : Mat K := Matrix.of ![a,b,c,0]
  have hh (w : Vec K) : Aᵀ.cramer w 3 = box a b c w := by
    have he : A.updateRow 3 w = Matrix.of ![a,b,c,w] := by
      ext i j
      fin_cases i <;> rfl
    exact (Matrix.cramer_transpose_apply A w 3).trans (congrArg Matrix.det he)
  have he : v = ∑ j, v j • coord j := by
    funext i
    simp [Finset.sum_apply,coord]
  calc
    _ = Aᵀ.cramer (∑ j, v j • coord j) 3 := by rw [← he,hh]
    _ = _ := by
      rw [map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [map_smul,Pi.smul_apply,smul_eq_mul,hh,mul_comm]

theorem rank_four_of (H : ∀ X Y : Mat K, X.det ≠ 0 → Y.det ≠ 0 → Prefix 1 X Y) :
    Case (Fin 4) K twoKnown := by
  apply build
  intro X Y hx hy
  obtain ⟨p,s,t,hh⟩ := H X Y hx hy
  refine ⟨_,s,t,single_mask p,?_⟩
  intro Z hz
  have h : (trial 1 X Y p s t * Z).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hh hz
  obtain ⟨w,hw⟩ := entry_perm _ h
  have hd (i : Idx) : box (column 1 (p i)) (column X (s i))
      (column Y (t i)) (column Z (w i)) ≠ 0 := by
    rw [four_expand]
    exact hw i
  refine ⟨w,?_⟩
  intro i v hv h1 h2 h3
  apply det_kernel (hd i)
  intro a
  fin_cases a
  · exact (four_eval _ _).trans (hv (p i) (by simp))
  · exact h1
  · exact h2
  exact h3

end Rota.Block
