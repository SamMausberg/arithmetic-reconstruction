import Arithmetic.Bases.FinalRow.RotaFieldDef

/-! Lexicographic permutation words for the finite sign calculations. -/
open Matrix Function
namespace Rota.Field5

def permList : List (Idx → Idx) :=
  [ ![0,1,2,3,4], ![0,1,2,4,3], ![0,1,3,2,4], ![0,1,3,4,2],
    ![0,1,4,2,3], ![0,1,4,3,2], ![0,2,1,3,4], ![0,2,1,4,3],
    ![0,2,3,1,4], ![0,2,3,4,1], ![0,2,4,1,3], ![0,2,4,3,1],
    ![0,3,1,2,4], ![0,3,1,4,2], ![0,3,2,1,4], ![0,3,2,4,1],
    ![0,3,4,1,2], ![0,3,4,2,1], ![0,4,1,2,3], ![0,4,1,3,2],
    ![0,4,2,1,3], ![0,4,2,3,1], ![0,4,3,1,2], ![0,4,3,2,1],
    ![1,0,2,3,4], ![1,0,2,4,3], ![1,0,3,2,4], ![1,0,3,4,2],
    ![1,0,4,2,3], ![1,0,4,3,2], ![1,2,0,3,4], ![1,2,0,4,3],
    ![1,2,3,0,4], ![1,2,3,4,0], ![1,2,4,0,3], ![1,2,4,3,0],
    ![1,3,0,2,4], ![1,3,0,4,2], ![1,3,2,0,4], ![1,3,2,4,0],
    ![1,3,4,0,2], ![1,3,4,2,0], ![1,4,0,2,3], ![1,4,0,3,2],
    ![1,4,2,0,3], ![1,4,2,3,0], ![1,4,3,0,2], ![1,4,3,2,0],
    ![2,0,1,3,4], ![2,0,1,4,3], ![2,0,3,1,4], ![2,0,3,4,1],
    ![2,0,4,1,3], ![2,0,4,3,1], ![2,1,0,3,4], ![2,1,0,4,3],
    ![2,1,3,0,4], ![2,1,3,4,0], ![2,1,4,0,3], ![2,1,4,3,0],
    ![2,3,0,1,4], ![2,3,0,4,1], ![2,3,1,0,4], ![2,3,1,4,0],
    ![2,3,4,0,1], ![2,3,4,1,0], ![2,4,0,1,3], ![2,4,0,3,1],
    ![2,4,1,0,3], ![2,4,1,3,0], ![2,4,3,0,1], ![2,4,3,1,0],
    ![3,0,1,2,4], ![3,0,1,4,2], ![3,0,2,1,4], ![3,0,2,4,1],
    ![3,0,4,1,2], ![3,0,4,2,1], ![3,1,0,2,4], ![3,1,0,4,2],
    ![3,1,2,0,4], ![3,1,2,4,0], ![3,1,4,0,2], ![3,1,4,2,0],
    ![3,2,0,1,4], ![3,2,0,4,1], ![3,2,1,0,4], ![3,2,1,4,0],
    ![3,2,4,0,1], ![3,2,4,1,0], ![3,4,0,1,2], ![3,4,0,2,1],
    ![3,4,1,0,2], ![3,4,1,2,0], ![3,4,2,0,1], ![3,4,2,1,0],
    ![4,0,1,2,3], ![4,0,1,3,2], ![4,0,2,1,3], ![4,0,2,3,1],
    ![4,0,3,1,2], ![4,0,3,2,1], ![4,1,0,2,3], ![4,1,0,3,2],
    ![4,1,2,0,3], ![4,1,2,3,0], ![4,1,3,0,2], ![4,1,3,2,0],
    ![4,2,0,1,3], ![4,2,0,3,1], ![4,2,1,0,3], ![4,2,1,3,0],
    ![4,2,3,0,1], ![4,2,3,1,0], ![4,3,0,1,2], ![4,3,0,2,1],
    ![4,3,1,0,2], ![4,3,1,2,0], ![4,3,2,0,1], ![4,3,2,1,0] ]

private def code (f : Idx → Idx) : ℕ :=
  (f 0).val + 5*((f 1).val + 5*((f 2).val + 5*((f 3).val + 5*(f 4).val)))

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

lemma permList_nodup : permList.Nodup := by
  apply List.Nodup.of_map code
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

end Rota.Field5
