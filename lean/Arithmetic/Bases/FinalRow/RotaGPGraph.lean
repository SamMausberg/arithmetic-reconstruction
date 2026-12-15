import Arithmetic.Bases.FinalRow.RotaGPCount
import Arithmetic.Bases.FinalRow.RotaGPEdges

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! Edge coordinates in a basis of good normals. -/

def adjacent (F : Cub → Vec K) (v : Idx → Vec K) (i : Idx) : Finset Idx :=
  Finset.univ.filter (fun j ↦ edge F (v i) (v j) ≠ 0)

lemma duals {W : Idx → Vec K} (h : LinearIndependent K W) :
    ∃ v : Idx → Vec K, LinearIndependent K v ∧
      ∀ i j, W i ⬝ᵥ v j = if i = j then 1 else 0 := by
  let M := Matrix.of W
  have hu : IsUnit M := (Matrix.linearIndependent_rows_iff_isUnit (A:=M)).1 h
  have hm : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  let v := column M⁻¹
  have hv (i j : Idx) : W i ⬝ᵥ v j = if i = j then 1 else 0 := by
    change (M * M⁻¹) i j = _
    rw [hm,Matrix.one_apply]
  refine ⟨v,?_,hv⟩
  rw [Fintype.linearIndependent_iff]
  intro c he i
  have he' := congrArg (fun z : Vec K ↦ W i ⬝ᵥ z) he
  simpa [dotProduct_sum,dotProduct_smul,hv] using he'

lemma graph_bound {F : Cub → Vec K} {W v : Idx → Vec K}
    (hv : LinearIndependent K v) (hd : ∀ i j, W i ⬝ᵥ v j = if i = j then 1 else 0)
    (ha : 5 ≤ finrank K (edges F 0))
    (hw : ∀ i, finrank K (edges F (W i)) ≤ 3) (i : Idx) :
    (adjacent F v i).card ≤ 2 := by
  let Q := fun e : Idx × Idx ↦ edge F (v e.1) (v e.2)
  have hle : edges F 0 ≤ span K (range Q) := by
    apply edges_le v _ (fun j k ↦ subset_span (mem_range_self (f:=Q) (j,k)))
    intro u _
    rw [hv.span_eq_top_of_card_eq_finrank (by simp [Vec,Idx])]
    exact mem_top
  have hp (j : Idx) (e : Idx × Idx) (h : avoids e j) : Q e ∈ edges F (W j) :=
    edge_mem_of_dot (by rw [hd,if_neg (Ne.symm h.1)]) (by rw [hd,if_neg (Ne.symm h.2)])
  convert support_bound Q (fun _ ↦ edge_self _ _)
    (ha.trans (Submodule.finrank_mono hle)) (fun j ↦ edges F (W j)) hw hp i using 2
  ext
  simp [adjacent,Q]

lemma graph_edge {F : Cub → Vec K} {W v : Idx → Vec K}
    (hv : LinearIndependent K v) (hd : ∀ i j, W i ⬝ᵥ v j = if i = j then 1 else 0)
    (ha : 5 ≤ finrank K (edges F 0))
    (hw : ∀ i, finrank K (edges F (W i)) ≤ 3) :
    ∃ i j : Idx, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ edge F (v 0) (v i) ≠ 0 ∧
      edge F (v 0) (v j) = 0 ∧ edge F (v i) (v j) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, edge F (v 0) (v i) ≠ 0 := by
    by_contra! hn
    have hle : edges F 0 ≤ edges F (W 0) := by
      apply edges_le v
      · intro i j
        by_cases hi : i = 0
        · rw [hi,hn]; exact zero_mem _
        by_cases hj : j = 0
        · rw [hj,edge_swap,hn,neg_zero]; exact zero_mem _
        exact edge_mem_of_dot (by rw [hd,if_neg (Ne.symm hi)])
          (by rw [hd,if_neg (Ne.symm hj)])
      intro u _
      rw [hv.span_eq_top_of_card_eq_finrank (by simp [Vec,Idx])]
      exact mem_top
    exact (by decide : ¬ 5 ≤ 3) (ha.trans ((Submodule.finrank_mono hle).trans (hw 0)))
  have hu := (Finset.card_union_le (adjacent F v 0) (adjacent F v i)).trans
    (Nat.add_le_add (graph_bound hv hd ha hw 0) (graph_bound hv hd ha hw i))
  obtain ⟨j,hj⟩ : ∃ j, j ∉ adjacent F v 0 ∪ adjacent F v i := by
    by_contra! hc
    have h := Finset.card_le_card
      (show Finset.univ ⊆ adjacent F v 0 ∪ adjacent F v i from fun j _ ↦ hc j)
    rw [Finset.card_univ,Fintype.card_fin] at h
    omega
  simp [adjacent] at hj
  refine ⟨i,j,?_,?_,?_,hi,hj.1,hj.2⟩
  · rintro rfl; exact hi (edge_self _ _)
  · rintro rfl; exact hi (by rw [edge_swap,hj.2,neg_zero])
  · rintro rfl; exact hi hj.1

lemma incident_space {F : Cub → Vec K} {v : Idx → Vec K} {i : Idx}
    (h : (adjacent F v i).card ≤ 2) :
    ∃ S : Submodule K (Cub → K), finrank K S ≤ 2 ∧
      ∀ j, edge F (v i) (v j) ∈ S := by
  let I := (adjacent F v i).image (fun j ↦ edge F (v i) (v j))
  refine ⟨span K (I : Set (Cub → K)),?_,?_⟩
  · have hu : I.card ≤ 2 := Finset.card_image_le.trans h
    exact (finrank_span_le_card (R:=K) (I : Set (Cub → K))).trans (by simpa)
  · intro j
    by_cases hj : edge F (v i) (v j) = 0
    · rw [hj]; exact zero_mem _
    · exact subset_span (show edge F (v i) (v j) ∈ I from
        Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩,rfl⟩)

lemma edge_sub_left (F : Cub → Vec K) (u v w : Vec K) :
    edge F (u-v) w = edge F u w - edge F v w := by
  rw [edge_swap, edge_sub_right, neg_sub, edge_swap _ w u, edge_swap _ w v]
  abel

lemma edge_corrected (F : Cub → Vec K) (u v e : Vec K) (a b : K) :
    edge F (u - a • e) (v - b • e) =
      edge F u v - b • edge F u e - a • edge F e v := by
  rw [edge_sub_left,edge_sub_right,edge_smul_left,edge_smul_right,
    edge_sub_right,edge_smul_right,edge_self,smul_zero,sub_zero]

end Rota.Field5.GP
