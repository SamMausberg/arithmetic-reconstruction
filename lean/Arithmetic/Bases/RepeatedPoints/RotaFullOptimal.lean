import Arithmetic.Bases.RepeatedPoints.RotaFullPricesStep

/-! A maximum-score system has the weighted cut inequality simultaneously
in every region. No ordering or tie-breaking rule is needed. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pruning.Zone
open Set Girth
variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ} {Z : Zone β ι n d L h k m} {F : Fin L → Set β}
  {D : ι → Set β} {r : Fin L} {i : ι} {G : Set β}

omit [Fintype β] in
lemma update_subset (h : G ⊆ F r) (a : Fin L) : Function.update F r G a ⊆ F a := by
  by_cases he : a = r
  · subst a; simpa using h
  simp [he]

lemma update_loss (Z : Zone β ι n d L h k m) (_hs : G ⊆ F r) (a : Fin L) :
    rk Z.M (F a) - rk Z.M (Function.update F r G a) ≤ rk Z.M (F r) - rk Z.M G := by
  by_cases he : a = r
  · subst a; simp
  simp [he]

lemma update_score (Z : Zone β ι n d L h k m) (hs : G ⊆ F r) :
    Z.score (Function.update F r G) = Z.score F + (rk Z.M (F r) - rk Z.M G) := by
  have he (a : Fin L) : n - rk Z.M (Function.update F r G a) =
      (n - rk Z.M (F a)) + (if a = r then rk Z.M (F r) - rk Z.M G else 0) := by
    by_cases ha : a = r
    · subst a
      rw [Function.update_self,if_pos rfl]
      have := rk_mono Z.M hs
      have := (rk_mono Z.M (subset_univ (F r))).trans_eq Z.rank
      omega
    simp [ha]
  simp only [score,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def Strong (Z : Zone β ι n d L h k m) (F : Fin L → Set β) (D : ι → Set β) : Prop :=
  ∀ r G, Closed Z.M G → G ⊆ F r → n-d ≤ rk Z.M G →
    10^12*n*(rk Z.M (F r) - rk Z.M G) ≤ loss (Z.T F D r) G + n*(Z.U F \ G).ncard

lemma improve (s : Z.State F D) (hs : G ⊆ F r) (hg : Closed Z.M G) (hh : n-d ≤ rk Z.M G)
    (hf : loss (Z.T F D r) G + n*(Z.U F \ G).ncard < 10^12*n*(rk Z.M (F r) - rk Z.M G)) :
    ∃ E, Z.State (Function.update F r G) E := by
  let q := rk Z.M (F r) - rk Z.M G
  let F' := Function.update F r G
  choose E he _ hle using fun i => (s.reserve i).extend Z.ground Z.rank (Z.bases i)
    (update_subset hs (Z.buffer i).1.1)
  have hd (i) : (E i \ D i).ncard ≤ q :=
    (hle i).trans (Z.update_loss hs _)
  refine ⟨E,?_,?_,he,?_⟩
  · intro a
    by_cases ha : a = r
    · subst a; simpa using hg
    simpa [ha] using s.flat a
  · intro a
    by_cases ha : a = r
    · subst a; simpa using hh
    simpa [ha] using s.high a
  calc
    Z.cost F' E ≤ (price n k * (Z.W F).ncard +
          (loss (Z.T F D r) G + n*(Z.U F \ G).ncard)) +
          ((∑ a, Z.rowCost F D a) + (L*(n*q) + loss (Z.T F D r) G)) :=
      Nat.add_le_add (s.mark_incr r G) (row_total_step Z r G hd)
    _ = Z.cost F D + ((loss (Z.T F D r) G + n*(Z.U F \ G).ncard) +
          (L*(n*q) + loss (Z.T F D r) G)) := by unfold cost; ac_rfl
    _ ≤ k*n*Z.score F + k*n*q := Nat.add_le_add s.budget (gains Z.par hf)
    _ = k*n*Z.score F' := by rw [← mul_add,Z.update_score hs]

theorem optimal (Z : Zone β ι n d L h k m) :
    ∃ F D, Z.State F D ∧ Z.Strong F D := by
  let S : Set ((Fin L → Set β) × (ι → Set β)) := {p | Z.State p.1 p.2}
  have ht : S.toFinset.Nonempty := ⟨(fun _ => univ,fun _ => ∅),mem_toFinset.mpr Z.top⟩
  obtain ⟨⟨F,D⟩,h,hm⟩ := Finset.exists_max_image S.toFinset (fun p => Z.score p.1) ht
  have st := mem_toFinset.mp h
  change Z.State F D at st
  refine ⟨F,D,st,?_⟩
  intro r G hg hs hh
  by_contra! hf
  obtain ⟨E,he⟩ := improve st hs hg hh hf
  have ht' : Z.score (Function.update F r G) ≤ Z.score F :=
    hm (Function.update F r G,E) (mem_toFinset.mpr he)
  rw [update_score Z hs] at ht'
  have hzero : rk Z.M (F r) - rk Z.M G = 0 := by omega
  rw [hzero,mul_zero] at hf
  exact (Nat.not_lt_zero _ hf).elim

end Rota.Full.Pruning.Zone
