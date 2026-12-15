import Arithmetic.Bases.FinalRow.RotaGPStar
import Arithmetic.Bases.FinalRow.RotaGPPencil

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! Degenerate opposite pairs in a projected cube of normals. -/

lemma disjoint_of_indep4 {u v x y : Vec K}
    (h : LinearIndependent K ![u,v,x,y]) :
    Disjoint (span K {u,v}) (span K {x,y}) := by
  apply Submodule.disjoint_def.2
  intro z hz hz'
  obtain ⟨a,b,hab⟩ := mem_span_pair.1 hz
  obtain ⟨c,d,hcd⟩ := mem_span_pair.1 hz'
  have h0 : ∑ i, ![a,b,-c,-d] i • (![u,v,x,y] i) = 0 := by
    rw [Fin.sum_univ_four]
    change a • u + b • v + (-c) • x + (-d) • y = 0
    rw [neg_smul,neg_smul,add_assoc (a • u+b • v),← neg_add,hab,hcd,add_neg_cancel]
  have ha : a = 0 := Fintype.linearIndependent_iff.1 h _ h0 0
  have hb : b = 0 := Fintype.linearIndependent_iff.1 h _ h0 1
  rw [← hab,ha,hb,zero_smul,zero_smul,add_zero]

lemma wedge_zero_lift {π : Vec K →ₗ[K] Quad K} {w x y : Vec K}
    (hπ : LinearMap.ker π = span K {w})
    (hi : LinearIndependent K ![x,y]) (h : wedge (π x) (π y) = 0) :
    w ∈ span K {x,y} := by
  have aux (z : Vec K) (hz : z ≠ 0) (hm : z ∈ span K {x,y}) (hk : π z = 0) :
      w ∈ span K {x,y} := by
    have hz' : z ∈ span K {w} := by rw [← hπ]; exact hk
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz'
    have hr : r ≠ 0 := fun hr ↦ hz (by rw [hr,zero_smul])
    exact ((span K {x,y}).smul_mem_iff hr).1 hm
  by_cases he : π x = 0
  · exact aux x (hi.ne_zero 0) left_span he
  obtain ⟨i,hx⟩ := Function.ne_iff.mp he
  change π x i ≠ 0 at hx
  apply aux (π x i • y - π y i • x)
  · intro eq
    have hz : (-π y i) • x + π x i • y = 0 := by
      rw [neg_smul,add_comm,← sub_eq_add_neg]; exact eq
    exact hx (LinearIndependent.pair_iff.1 hi _ _ hz).2
  · exact sub_mem ((span K {x,y}).smul_mem _ right_span)
      ((span K {x,y}).smul_mem _ left_span)
  · rw [map_sub,map_smul,map_smul]
    ext j
    exact wedge_zero h i j

private lemma parity :
    ∀ (s : Cub) (i j : Row), ∃ k, flip (flip (flip s 0) i) j = flip s k ∨
      flip (flip (flip s 0) i) j = flip (opp s) k := by
  decide +kernel

lemma bad_star (D : Cub → Prop) (hop : ∀ s, D s → D (opp s))
    (hadj : ∀ s, D s → ∀ i, ¬ D (flip s i))
    (hcov : ∀ s, ¬ D s → (∀ i, ¬ D (flip s i)) → False) :
    ∃ s, ∀ i, D (flip s i) := by
  have ex : ∃ s, D s := by
    by_contra! hn
    exact hcov _ (hn (vertex 0)) (fun _ ↦ hn _)
  obtain ⟨s,hs⟩ := ex
  refine ⟨flip s 0, fun i ↦ ?_⟩
  by_contra hi
  apply hcov _ hi
  intro j
  obtain ⟨k, hk | hk⟩ := parity s i j
  · rw [hk]; exact hadj _ hs k
  · rw [hk]; exact hadj _ (hop _ hs) k

lemma projected_cube {m : Row → Bool → Vec K} {F : Cub → Vec K}
    (hg : General m) (p : Pattern m F) {π : Vec K →ₗ[K] Quad K} {w : Vec K}
    (hπ : LinearMap.ker π = span K {w}) (hw : w ≠ 0)
    (W : Submodule K (Six K)) (hW : finrank K W ≤ 2)
    (hv : ∀ s, wedge (π (F s)) (π (F (opp s))) ∈ W) :
    ∃ s, ∀ i, w ∈ span K {F (flip s i), F (opp (flip s i))} := by
  let D (s : Cub) := wedge (π (F s)) (π (F (opp s))) = 0
  have hd (s : Cub) (hs : D s) : w ∈ span K {F s, F (opp s)} :=
    wedge_zero_lift hπ (p.opposite_independent s) hs
  have hop (s : Cub) (hs : D s) : D (opp s) := by
    have e : opp (opp s) = s := by ext; simp [opp]
    unfold D at hs ⊢
    rw [e, wedge_flip, hs, neg_zero]
  have hadj (s : Cub) (hs : D s) (i : Row) : ¬ D (flip s i) := fun hi ↦
    hw (Submodule.disjoint_def.1 (disjoint_of_indep4 (adjacent_independent hg p s i))
      _ (hd _ hs) (hd _ hi))
  have hr : finrank K (LinearMap.ker π) = 1 := by rw [hπ,finrank_span_singleton hw]
  have hcov (s : Cub) (hs : ¬ D s) (ht : ∀ i, ¬ D (flip s i)) : False := by
    apply pencil_excluded (π (F s)) (π (F (opp s))) (fun i ↦ π (F (flip s i)))
      (fun i ↦ π (F (opp (flip s i)))) hs ht _ _ _ W hW (hv s) (fun i ↦ hv (flip s i))
    · intro U hU
      have h := projected_rank (p.neighbors_independent s) π (P:=U) hU
      rw [Fintype.card_fin,hr] at h
      omega
    · intro U hx hU
      have h := projected_rank (p.star_independent s) π (P:=U)
        (Fin.cases hx hU)
      rw [Fintype.card_fin,hr] at h
      omega
    · intro i U hx hy ha hb
      have h := projected_rank (adjacent_independent hg p s i) π (P:=U) (by
        intro k
        fin_cases k
        · exact hx
        · exact hy
        · exact ha
        · exact hb)
      rw [Fintype.card_fin,hr] at h
      omega
  obtain ⟨s,hs⟩ := bad_star D hop hadj hcov
  exact ⟨s,fun i ↦ hd _ (hs i)⟩

end Rota.Field5.GP
