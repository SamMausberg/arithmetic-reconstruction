import Arithmetic.Bases.RepeatedPoints.RotaFullLayer

/-! Reserving an extending basis of a contraction, with precisely
the rank drop as the allowance for new reservations. -/
noncomputable section
namespace Rota.Full.Pruning
open Set Girth
variable {β : Type*} [Fintype β] {M : Matroid β} {G F B D : Set β} {n : ℕ}

structure Reserve (M : Matroid β) (n : ℕ) (B F D : Set β) : Prop where
  inside : D ⊆ B \ F
  count : D.ncard ≤ n - rk M F
  spans : M.closure (F ∪ D) = univ

lemma complete (hm : M.E = univ) (hn : rk M univ = n) (hb : M.IsBase B)
    (F : Set β) {A : Set β} (ha : A ⊆ B \ F) :
    ∃ D, A ⊆ D ∧ D ⊆ B \ F ∧ M.closure (F ∪ D) = univ ∧
      D.ncard ≤ A.ncard + (n - rk M (F ∪ A)) := by
  by_cases h : B ⊆ M.closure (F ∪ A)
  · have he := M.closure_subset_closure h
    rw [hb.closure_eq,hm,M.closure_closure] at he
    exact ⟨A,Subset.rfl,ha,Subset.antisymm (subset_univ _) he,Nat.le_add_right _ _⟩
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  have hxF : x ∉ F := fun h => hx' (include_cl hm _ (.inl h))
  have hstep : rk M (F ∪ insert x A) = rk M (F ∪ A) + 1 := by
    rw [union_insert]
    exact rk_insert_of_notMem (e := x) ⟨by simp [hm],hx'⟩
  have hl := (rk_mono M (subset_univ (F ∪ insert x A))).trans_eq hn
  obtain ⟨D,hi,hh,hc,hd⟩ := complete hm hn hb F (insert_subset_iff.mpr ⟨⟨hx,hxF⟩,ha⟩)
  refine ⟨D,(subset_insert x A).trans hi,hh,hc,?_⟩
  have := ncard_insert_le x A
  omega
termination_by n - rk M (F ∪ A)
decreasing_by omega

lemma Reserve.extend (hm : M.E = univ) (hn : rk M univ = n) (hb : M.IsBase B)
    (hd : Reserve M n B F D) (hs : G ⊆ F) :
    ∃ D', Reserve M n B G D' ∧ D ⊆ D' ∧ (D' \ D).ncard ≤ rk M F - rk M G := by
  obtain ⟨E,hde,he,hc,hb'⟩ := complete hm hn hb G (hd.inside.trans (diff_subset_diff_right hs))
  have hf : rk M (F ∪ D) = n := by rw [← rk_closure,hd.spans,hn]
  have h := rank_sub M F (G ∪ D)
  rw [← union_assoc,union_eq_self_of_subset_right hs,hf] at h
  have h₁ := rk_mono M (show G ⊆ F ∩ (G ∪ D) from subset_inter hs subset_union_left)
  have h₂ := (rk_mono M (subset_univ F)).trans_eq hn
  have h₃ := rk_mono M hs
  have := hd.count
  have := ncard_diff_add_ncard_of_subset hde
  exact ⟨E,⟨he,by omega,hc⟩,hde,by omega⟩

end Rota.Full.Pruning
