import Arithmetic.Bases.Triangles.RotaTriangleStripForms

/-! # Degree and size bounds for the positive faces -/
noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip
open Finset
variable {Γ I X : Type*} [Fintype I] [Fintype X]

lemma sum_unit (P : X → Prop) : (∑ i, unit (P i)) = {i | P i}.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  simp [unit]

lemma split_card {A B : Type*} [Fintype A] [Fintype B] (P : A ⊕ B → Prop) :
    {x | P x}.ncard = {x | P (.inl x)}.ncard + {x | P (.inr x)}.ncard := by
  rw [← sum_unit,← sum_unit,← sum_unit,Fintype.sum_sum_type]

private lemma moved_count (e : Equiv.Perm I) (i : I) :
    {x : Moved e | x.val = i}.ncard ≤ 1 :=
  (Set.ncard_le_one).mpr fun _ h _ h' ↦ Subtype.ext
    ((show _ = i from h).trans (show _ = i from h').symm)

private lemma bridge_count (e : Equiv.Perm I) (U : Set I) :
    {x : Moved e | ({x.val,e x.val} : Set I) = U}.ncard ≤ 2 := by
  let S := {x : Moved e | ({x.val,e x.val} : Set I) = U}
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have hb : S.ncard ≤ U.ncard := by
      refine Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro y hy
      rw [← show ({y.val,e y.val} : Set I) = U from hy]
      simp
    rw [← show ({x.val,e x.val} : Set I) = U from hx, Set.ncard_pair (Ne.symm x.property)] at hb
    exact hb
  change S.ncard ≤ 2
  simp [Set.not_nonempty_iff_eq_empty.mp hs]

namespace Walk
variable (W : Walk Γ I)

lemma low (a : Vertex Γ I) (ha : a ∉ W.faces.anchor) : (W.faces.incident a).ncard ≤ 4 := by
  rcases a with x | ⟨j,i⟩ | ⟨b,U⟩
  · exact (ha rfl).elim
  · have hu := moved_count W.u i
    have hv := moved_count W.v i
    have hj : {x : I | W.u (W.v x) = i}.ncard ≤ 1 := by
      exact (Set.ncard_le_one).mpr fun x hx y hy ↦ W.v.injective (W.u.injective
        ((show W.u (W.v x) = i from hx).trans (show W.u (W.v y) = i from hy).symm))
    have hk : {x : Moved W.v | W.u x.val = i}.ncard ≤ 1 := by
      exact (Set.ncard_le_one).mpr fun x hx y hy ↦ Subtype.ext (W.u.injective
        ((show W.u x.val = i from hx).trans (show W.u y.val = i from hy).symm))
    fin_cases j <;>
      simp [Positive.incident,faces,side,Face,split_card,edge,left,center,right,
        anchor,aux,bridge] <;> omega
  · cases b <;>
      simp [Positive.incident,faces,side,Face,split_card,edge,left,
        anchor,aux,bridge] <;>
      exact (bridge_count _ _).trans (by decide)

lemma high {R : Graph Γ Γ Γ} {K : ℕ} (h : Indexing W R K)
    (a : Vertex Γ I) (ha : a ∈ W.faces.anchor) : (W.faces.incident a).ncard ≤ K := by
  rcases a with ⟨j,x⟩ | z
  · have hu := h.da x
    simp only [next_apply] at hu
    fin_cases j <;>
      simp [Positive.incident,faces,side,Face,split_card,edge,left,center,right,
        anchor,aux,bridge] <;>
      first | exact hu | exact h.db x | exact h.dc x
  · contradiction

lemma volume : Nat.card (Face W) ≤ 5*Nat.card I := by
  have hu : Fintype.card (Moved W.u) ≤ Fintype.card I := Fintype.card_subtype_le _
  have hv : Fintype.card (Moved W.v) ≤ Fintype.card I := Fintype.card_subtype_le _
  simp only [Nat.card_eq_fintype_card,Face,Fintype.card_sum]
  omega

lemma small {R : Graph Γ Γ Γ} {K : ℕ} (h : Indexing W R K) (hs : 50*Nat.card I ≤ K^2) :
    W.faces.Small K :=
  ⟨W.low,W.high h,by have := W.volume; omega⟩

end Walk
end Rota.Triangle.Strip
