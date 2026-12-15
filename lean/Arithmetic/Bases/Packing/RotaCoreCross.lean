import Arithmetic.Bases.Packing.RotaCoreReserve

/-! The common contraction cannot cross the threshold e+d while
its potential is strictly below the target. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c a : α → ι} {E I A : Set ι}
    {D R F X : Set α} {U : Set β} {n d t : ℕ}

/-- A low-rank set sees independent new physical points in every column. -/
lemma Piece.free_value (g : Geometry M p n d) (s : Piece p c E D a)
    (ha : ∀ x ∈ D, a x ∈ A) (hd : 1 ≤ d) (hs : E.ncard + d ≤ n-rk M X)
    (hs' : 0 < E.ncard) :
    value M D a A X = (D \ (p ⁻¹' (p '' X))).ncard := by
  let Y := D \ (p ⁻¹' (p '' X))
  have he : Y ∩ cohort a A = Y := inter_eq_self_of_subset_left fun x hx ↦ ha x hx.1
  calc
    _ = ∑ j ∈ A.toFinset, (part Y a j).ncard := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : part Y a j = part D a j \ (p ⁻¹' (p '' X)) := by
        ext
        simp [Y,part]
        tauto
      rw [hj]
      have := s.size j
      exact g.add_free (s.point j) (by omega) (by omega)
    _ = _ := by rw [← count_rows,he]

lemma high_corank (h : Input M c n) (g : Geometry M p n d)
    (s : Piece p c E (cohort c E) a) (hd : 1 ≤ d)
    (hs : E.ncard + d ≤ n-rk M X) (I : Set ι) :
    (I.ncard + E.ncard) * (n-rk M X) ≤
      (cohort c I \ X).ncard + value M (cohort c E) a Set.univ X := by
  rw [Nat.add_mul]
  refine Nat.add_le_add (h.outside X I) ?_
  by_cases hE : 0 < E.ncard
  · rw [s.free_value g (fun _ _ ↦ mem_univ _) hd hs hE]
    simpa only [g.flatten] using h.outside (p ⁻¹' (p '' X)) E
  · simp [Nat.eq_zero_of_not_pos hE]

variable [Fintype β]

lemma lost_external (h : Input M c n) (g : Geometry M p n d)
    (r : Groups E I A n t) (s : Near p c U E n d t)
    (hx : potential M c E I A D a X ≤ (I.ncard + E.ncard)*n)
    (hs : rk M X < n-d) :
    (p '' X \ U).ncard ≤ n-U.ncard + (n-rk M X) := by
  have hu := missing_common h g r s hx
  have he := g.narrow X hs
  have ha := ncard_diff_add_ncard_of_subset
    (show p '' X ∩ U ⊆ p '' X from inter_subset_left)
  have hb := ncard_diff_add_ncard_of_subset (show p '' X ∩ U ⊆ U from inter_subset_right)
  rw [diff_self_inter] at ha
  rw [inter_comm,diff_self_inter,inter_comm] at hb
  omega

omit [Fintype β] in
lemma deleted_mass (h : Input M c n) (g : Geometry M p n d)
    (i : Initial p c U E A D a) (re : Reserve M c X R) :
    A.ncard * E.ncard ≤
      E.ncard * (n-rk M X) + E.ncard * (p '' X \ U).ncard +
        ((D \ R) \ (p ⁻¹' (p '' X))).ncard := by
  let Z := p '' X \ U
  have hc : D ⊆ (R ∩ cohort c E) ∪ (cohort p Z ∩ cohort c E) ∪
      ((D \ R) \ (p ⁻¹' (p '' X))) := by
    intro x hx
    by_cases hr : x ∈ R
    · exact .inl (.inl ⟨hr,i.piece.inside hx⟩)
    by_cases hp : p x ∈ p '' X
    · exact .inl (.inr ⟨⟨hp,i.outside x hx⟩,i.piece.inside hx⟩)
    exact .inr ⟨⟨hx,hr⟩,hp⟩
  have hv : rk M (cohort p Z) ≤ Z.ncard := (g.bound _).trans
    (ncard_le_ncard (Set.image_preimage_subset _ _))
  have hu := (ncard_le_ncard hc).trans (ncard_union_le _ _)
  rw [i.card] at hu
  exact hu.trans (Nat.add_le_add_right ((ncard_union_le _ _).trans (Nat.add_le_add
    (re.mass h E).le ((h.mass _ E).trans (Nat.mul_le_mul_left _ hv)))) _)

lemma no_crossing (h : Input M c n) (g : Geometry M p n d)
    (r : Groups E I A n t) (s : Near p c U E n d t)
    (i : Initial p c U E A D a) (re : Reserve M c X R)
    (hx : potential M c E I A (D \ R) a X < (I.ncard + E.ncard)*n)
    (hu : n-rk M X ≤ 4*(E.ncard+d)) : n-rk M X < E.ncard+d := by
  have hv := hx
  rw [potential_expand _ _ _ _ _ _ _ _ (r.count s).1] at hv
  have hw := h.outside X I
  have hs := Nat.sub_add_cancel (h.bound X)
  have hl : value M (D \ R) a A X < E.ncard*(n-rk M X) := by
    nlinarith only [hv,hw,congrArg ((I.ncard + E.ncard) * ·) hs]
  have hE : 0 < E.ncard := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt hl)
  by_contra! hh
  have hn := lost_external h g r s hx.le (by have := s.pos; omega)
  have hd := deleted_mass h g i re
  have hnum : (n-rk M X) + (p '' X \ U).ncard + (n-rk M X) ≤ A.ncard := by
    have := r.wa
    have := s.small
    omega
  have hu' := Nat.mul_le_mul_left E.ncard hnum
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm E.ncard A.ncard] at hu'
  rw [(i.piece.matches (show D \ R ⊆ D from diff_subset)).free_value g
    (fun x hx ↦ i.slots x hx.1) s.pos hh hE] at hl
  omega

end Rota.Concentrated
