import Arithmetic.Bases.FinalRow.RotaFourCode

/-!
# Word signs and permutation enumeration in rank four
-/
open Matrix Function
namespace Rota.Field4

def signFactor (i j : Idx) : ℤ := if i = j then 0 else if i < j then 1 else -1

def wordSign (w : Word) : ℤ :=
  signFactor (w 0) (w 1) * signFactor (w 0) (w 2) * signFactor (w 0) (w 3) *
    signFactor (w 1) (w 2) * signFactor (w 1) (w 3) * signFactor (w 2) (w 3)

lemma wordSign_product (w : Idx → Idx) :
    wordSign w = ∏ j, ∏ i ∈ Finset.Iio j, signFactor (w i) (w j) := by
  have h₀ : Finset.Iio (0 : Idx) = ∅ := by decide
  have h₁ : Finset.Iio (1 : Idx) = {0} := by decide
  have h₂ : Finset.Iio (2 : Idx) = {0,1} := by decide
  have h₃ : Finset.Iio (3 : Idx) = {0,1,2} := by decide
  rw [Fin.prod_univ_four,h₀,h₁,h₂,h₃,wordSign]
  simp +decide
  ring

theorem wordSign_perm (p : Perm) : wordSign p = (Equiv.Perm.sign p : ℤ) := by
  rw [wordSign_product,Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [Units.coe_prod]
  refine Finset.prod_congr rfl (fun j _ ↦ Finset.prod_congr rfl (fun i hi ↦ ?_))
  have hne := p.injective.ne (Finset.mem_Iio.mp hi).ne
  by_cases h : p i < p j <;> simp [signFactor,hne,h]

lemma wordSign_rep {w : Idx → Idx} {i j : Idx} (hi : i < j) (he : w i = w j) :
    wordSign w = 0 := by
  rw [wordSign_product]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine Finset.prod_eq_zero (Finset.mem_Iio.mpr hi) ?_
  simp [signFactor,he]

variable {K : Type*} [Field K]

theorem det_coord_rows (w : Idx → Idx) :
    (Matrix.of (fun i ↦ (coord (w i) : Vec K))).det = (wordSign w : K) := by
  by_cases hi : Injective w
  · let p := Equiv.ofBijective w (hi.bijective_of_nat_card_le (le_refl _))
    have he : Matrix.of (fun i ↦ (coord (w i) : Vec K)) =
        (1 : Mat K).submatrix p id := by
      ext i j
      rw [Matrix.submatrix_apply,Matrix.one_apply,Matrix.of_apply,coord]
      change (if j = w i then _ else _) = (if w i = j then _ else _)
      simp only [eq_comm (a := j) (b := w i)]
    have hp : wordSign w = (Equiv.Perm.sign p : ℤ) := wordSign_perm p
    rw [he,Matrix.det_permute,Matrix.det_one,mul_one,hp]
  obtain ⟨i,j,he,hne⟩ := not_injective_iff.mp hi
  have hh : wordSign w = 0 := hne.lt_or_gt.elim
    (fun h ↦ wordSign_rep h he) (fun h ↦ wordSign_rep h he.symm)
  rw [hh,Int.cast_zero]
  exact Matrix.det_zero_of_row_eq hne (congrArg coord he)

def permList : List Word :=
  [![0,1,2,3],
   ![0,1,3,2],
   ![0,2,1,3],
   ![0,2,3,1],
   ![0,3,1,2],
   ![0,3,2,1],
   ![1,0,2,3],
   ![1,0,3,2],
   ![1,2,0,3],
   ![1,2,3,0],
   ![1,3,0,2],
   ![1,3,2,0],
   ![2,0,1,3],
   ![2,0,3,1],
   ![2,1,0,3],
   ![2,1,3,0],
   ![2,3,0,1],
   ![2,3,1,0],
   ![3,0,1,2],
   ![3,0,2,1],
   ![3,1,0,2],
   ![3,1,2,0],
   ![3,2,0,1],
   ![3,2,1,0]]

lemma permList_nodup : permList.Nodup := by
  apply List.Nodup.of_map (fun f : Word ↦ (f 0).val + 4*((f 1).val + 4*((f 2).val + 4*(f 3).val)))
  decide +kernel

lemma permList_bijective : ∀ f ∈ permList, Bijective f := by
  have hh : permList.all (fun f ↦ decide (Injective f)) = true := by decide +kernel
  intro f hf
  have hi : Injective f := of_decide_eq_true (List.all_eq_true.mp hh _ hf)
  exact hi.bijective_of_nat_card_le (le_refl _)

theorem permList_sum {K : Type*} [Field K] (f : (Idx → Idx) → K) :
    (permList.map f).sum = ∑ p : Perm, f p := by
  classical
  let g (p : Perm) : Idx → Idx := p
  have hi : Injective g := fun _ _ he ↦ Equiv.ext (congrFun he)
  have hs : permList.toFinset = Finset.univ.image g := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      have hb := permList_bijective p (List.mem_toFinset.mp hp)
      exact Finset.mem_image.mpr ⟨Equiv.ofBijective p hb,Finset.mem_univ _,rfl⟩
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,List.toFinset_card_of_nodup permList_nodup]
    decide
  rw [← List.sum_toFinset f permList_nodup,hs,Finset.sum_image hi.injOn]

end Rota.Field4
