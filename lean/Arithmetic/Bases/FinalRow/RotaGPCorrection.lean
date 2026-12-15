import Arithmetic.Bases.FinalRow.RotaGPGraph

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

lemma corrected_conflict {F : Cub → Vec K} {v : Idx → Vec K} {i j : Idx}
    (hv : LinearIndependent K v) (ha : 5 ≤ finrank K (edges F 0))
    (hS : (adjacent F v i).card ≤ 2)
    (hi : edge F (v 0) (v i) ≠ 0) (hj : edge F (v 0) (v j) = 0)
    (hij : edge F (v i) (v j) = 0)
    {w : Vec K} (hw : finrank K (edges F w) ≤ 3)
    (hwi : w ⬝ᵥ v i ≠ 0) (hwj : w ⬝ᵥ v j ≠ 0) : False := by
  obtain ⟨S, hsr, hs⟩ := incident_space hS
  let P := edges F w
  let c (a : Idx) := (w ⬝ᵥ v a) / (w ⬝ᵥ v i)
  have hdot (a : Idx) : w ⬝ᵥ (v a - c a • v i) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ hwi,sub_self]
  have hc (a b : Idx) : edge F (v a) (v b) -
      c b • edge F (v a) (v i) - c a • edge F (v i) (v b) ∈ P := by
    rw [← edge_corrected]
    exact edge_mem_of_dot (hdot a) (hdot b)
  have ht : edge F (v 0) (v i) ∈ P := by
    have hh := hc 0 j
    rw [hj,hij,smul_zero,sub_zero,zero_sub] at hh
    exact (P.smul_mem_iff (show c j ≠ 0 from div_ne_zero hwj hwi)).1
      ((P.neg_mem_iff).1 hh)
  have hl : 1 ≤ finrank K (P ⊓ S : Submodule K (Cub → K)) := by
    apply Submodule.one_le_finrank_iff.2
    intro he
    have hm : edge F (v 0) (v i) ∈ P ⊓ S :=
      ⟨ht,by rw [edge_swap]; exact S.neg_mem (hs 0)⟩
    rw [he] at hm
    exact hi hm
  have hle : edges F 0 ≤ P ⊔ S := by
    apply edges_le v
    · intro a b
      have hm : edge F (v a) (v i) ∈ S := by rw [edge_swap]; exact S.neg_mem (hs a)
      exact Submodule.mem_sup.2 ⟨_,hc a b,_,
        S.add_mem (S.smul_mem (c a) (hs b)) (S.smul_mem (c b) hm), by abel⟩
    · intro u _
      rw [hv.span_eq_top_of_card_eq_finrank (by simp [Vec,Idx])]
      exact mem_top
  have h5 := ha.trans (Submodule.finrank_mono hle)
  have he := Submodule.finrank_sup_add_finrank_inf_eq P S
  change finrank K P ≤ 3 at hw
  omega

lemma dual_coordinate {W v : Idx → Vec K} {x : Vec K} {i : Idx}
    (hW : LinearIndependent K W) (hd : ∀ i j, W i ⬝ᵥ v j = if i = j then 1 else 0)
    (hx : ∀ l, l ≠ i → W l ⬝ᵥ x = 0) :
    x = (W i ⬝ᵥ x) • v i := by
  apply sub_eq_zero.mp
  apply dot_zero_of_basis hW
  intro l
  rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,hd]
  split
  next he => rw [he,smul_eq_mul,mul_one,sub_self]
  next he => rw [hx _ he,smul_zero,sub_self]

lemma star_conflict {F : Cub → Vec K} (ha : 5 ≤ finrank K (edges F 0))
    (u : Row → Vec K) (x : Vec K) (f : Row → Vec K)
    (hx : x ≠ 0) (hz : ∀ i, x ⬝ᵥ u i = 0)
    (hf : ∀ i j, f i ⬝ᵥ u j = 0 ↔ i ≠ j)
    (hw : finrank K (edges F x) ≤ 3) (hg : ∀ i, finrank K (edges F (f i)) ≤ 3)
    (hm : ∀ a b : Row, a ≠ b → ∃ w, finrank K (edges F w) ≤ 3 ∧
      w ⬝ᵥ u a ≠ 0 ∧ w ⬝ᵥ u b ≠ 0) : False := by
  let W := star x f
  have hW : LinearIndependent K W := star_independent u hx hz hf
  obtain ⟨v,hv,hd⟩ := duals hW
  have hb : ∀ i, finrank K (edges F (W i)) ≤ 3 := Fin.cases hw hg
  obtain ⟨i,j,hi,hj,ne,h0i,h0j,hij⟩ := graph_edge hv hd ha hb
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  obtain ⟨w,hwr,hwa,hwb⟩ := hm a b (fun he ↦ ne (he ▸ rfl))
  have he (c : Row) (hn : w ⬝ᵥ u c ≠ 0) : w ⬝ᵥ v c.succ ≠ 0 := by
    have hc : ∀ l : Idx, l ≠ c.succ → W l ⬝ᵥ u c = 0 := by
      refine Fin.cases (fun _ ↦ hz _) (fun k hk ↦ ?_)
      exact (hf k c).2 (fun h ↦ hk (congrArg Fin.succ h))
    intro h
    apply hn
    rw [dual_coordinate hW hd hc,dotProduct_smul,h,smul_zero]
  exact corrected_conflict hv ha (graph_bound hv hd ha hb _) h0i h0j hij hwr
    (he a hwa) (he b hwb)

end Rota.Field5.GP
