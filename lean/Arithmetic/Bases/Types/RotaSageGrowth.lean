import Arithmetic.Bases.Types.RotaSageComplete

/-!
# Rank increase under a refinement

The same occurrence count in a smaller set has at least the old
marginal rank. When an occurrence disappears from all children,
we may still remove this point first if its parent contains the
whole set currently under consideration. The safe-order condition
is purely combinatorial and includes nested compensating reserves.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Sage
open Binary Repeat

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {C X : Finset α} {P : ι → Finset α} {Q : κ → Finset α}
    {f : κ → ι} {t : ℕ}

/-- At least one label can be treated first in every remaining set. -/
def Safe (C : Finset α) (P : ι → Finset α) (Q : κ → Finset α) (f : κ → ι) : Prop :=
  ∀ X ⊆ C, X.Nonempty → ∃ x ∈ X, ∀ i, x ∈ P i → X ⊆ P i ∨ ∃ j, f j = i ∧ x ∈ Q j

omit [Fintype ι] [Fintype κ] in
/-- A single block can lose arbitrary labels on the transition. -/
lemma safe_one (i₀ : ι) (h : ∀ i, i ≠ i₀ → ∀ x ∈ P i, ∃ j, f j = i ∧ x ∈ Q j) :
    Safe C P Q f := by
  intro X _ hX
  by_cases hs : X ⊆ P i₀
  · obtain ⟨x,hx⟩ := hX
    refine ⟨x,hx,fun i hi ↦ ?_⟩
    by_cases e : i = i₀
    · exact .inl (e.symm ▸ hs)
    · exact .inr (h i e x hi)
  · obtain ⟨x,hx,hout⟩ := not_subset.mp hs
    exact ⟨x,hx,fun i hi ↦ .inr (h i (by rintro rfl; contradiction) x hi)⟩

private def due (R : Rank α) (x : α) (X S : Finset α) : ℕ :=
  R (S ∩ insert x X) - R (S ∩ X) - (if x ∈ S then 1 else 0) * (R (insert x X) - R X)

private lemma due_eq (R : Rank α) (x : α) (X S : Finset α) :
    R (S ∩ insert x X) =
      R (S ∩ X) + (if x ∈ S then 1 else 0) * (R (insert x X) - R X) + due R x X S := by
  unfold due
  by_cases hx : x ∈ S
  · have he : S ∩ insert x X = insert x (S ∩ X) := by ext; simp; grind
    have hm := R.marginal (show S ∩ X ⊆ X from inter_subset_right) {x}
    simp only [union_singleton] at hm
    have := R.mono (subset_insert x X)
    rw [he,if_pos hx,one_mul]
    omega
  · have he : S ∩ insert x X = S ∩ X := by ext; simp; grind
    rw [he,if_neg hx]
    simp

private lemma due_mono (R : Rank α) {x : α} {X S T : Finset α} (hs : S ⊆ T) (hx : x ∈ S) :
    due R x X T ≤ due R x X S := by
  have ha : S ∩ insert x X = insert x (S ∩ X) := by ext; simp; grind
  have hb : T ∩ insert x X = insert x (T ∩ X) := by ext; simp; grind
  have hm := R.marginal (show S ∩ X ⊆ T ∩ X from inter_subset_inter hs Subset.rfl) {x}
  simp only [union_singleton] at hm
  have h₁ := due_eq R x X T
  have h₂ := due_eq R x X S
  rw [hb,if_pos (hs hx)] at h₁
  rw [ha,if_pos hx] at h₂
  omega

private lemma sum_due (R : Rank α) (x : α) (X : Finset α) (P : ι → Finset α) :
    ∑ i, R (P i ∩ insert x X) =
      (∑ i, R (P i ∩ X)) + freq P x * (R (insert x X) - R X) + ∑ i, due R x X (P i) := by
  simp_rw [due_eq R x X]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul]
  rfl

lemma growth (R : Rank α) (hP : ∀ i, P i ⊆ C) (hsub : ∀ j, Q j ⊆ P (f j))
    (hs : Safe C P Q f) (hf : ∀ x ∈ C, freq Q x = freq P x + t) :
    (∑ i, R (P i)) + t * R C ≤ ∑ j, R (Q j) := by
  suffices hw : ∀ X ⊆ C, (∑ i, R (P i ∩ X)) + t * R X ≤ ∑ j, R (Q j ∩ X) by
    simpa only [inter_eq_left.mpr (hP _),inter_eq_left.mpr ((hsub _).trans (hP _))] using hw C Subset.rfl
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hX
    obtain rfl | hne := X.eq_empty_or_nonempty
    · simp
    obtain ⟨x,hx,he⟩ := hs X hX hne
    let Y := X.erase x
    have hy : insert x Y = X := insert_erase hx
    have hi := ih Y (erase_ssubset hx) ((erase_subset _ _).trans hX)
    have hd : (∑ i, due R x Y (P i)) ≤ ∑ j, due R x Y (Q j) := by
      rw [← sum_fiberwise univ f]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hp : x ∈ P i
      · rcases he i hp with ha | ⟨j,hj,hj'⟩
        · have hb : Y ⊆ P i := (erase_subset _ _).trans ha
          simp only [due,hy,inter_eq_right.mpr ha,inter_eq_right.mpr hb,if_pos hp,
            one_mul, Nat.sub_self, Nat.zero_le]
        · have hj'' : j ∈ univ.filter (fun k ↦ f k = i) := by simp [hj]
          exact (due_mono (R := R) (X := Y) (hj ▸ hsub j) hj').trans
            (single_le_sum (f := fun k ↦ due R x Y (Q k)) (fun _ _ ↦ Nat.zero_le _) hj'')
      · have he' : P i ∩ insert x Y = P i ∩ Y := by ext; simp; grind
        simp [due, he']
    have hxy : R X = R Y + (R (insert x Y) - R Y) := by
      rw [hy,Nat.add_sub_of_le (R.mono (erase_subset _ _))]
    have ht := congrArg (fun z ↦ t*z) hxy
    simp only [mul_add] at ht
    have h₁ := sum_due R x Y P
    have h₂ := sum_due R x Y Q
    rw [hf x (hX hx),add_mul] at h₂
    rw [hy] at h₁ h₂ ht
    omega

omit [Fintype κ] in
private lemma rank_biUnion (R : Rank α) (V : κ → Finset α) (S : Finset κ) :
    R (S.biUnion V) ≤ ∑ j ∈ S, R (V j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (R.subadd _ _).trans (Nat.add_le_add_left ih _)

/-- Earlier entries can be divided arbitrarily among the children. -/
lemma growth_with_old (R : Rank α) (hP : ∀ i, P i ⊆ C)
    (hsub : ∀ j, Q j ⊆ P (f j)) (hs : Safe C P Q f)
    (hf : ∀ x ∈ C, freq Q x = freq P x + t)
    {U : ι → Finset α} {V : κ → Finset α}
    (hp : ∀ i x, x ∈ U i → ∃ j, f j = i ∧ x ∈ V j) :
    (∑ i, R (P i ∪ U i)) + t * R C ≤ ∑ j, R (Q j ∪ V j) := by
  have hg := growth R hP hsub hs hf
  have hd : (∑ i, R.contract (P i) (U i)) ≤ ∑ j, R.contract (Q j) (V j) := by
    rw [← sum_fiberwise univ f]
    refine sum_le_sum fun i _ ↦ ?_
    have hx : U i ⊆ (univ.filter (fun j ↦ f j = i)).biUnion V := by
      intro x hm
      obtain ⟨j,hj,hj'⟩ := hp i x hm
      exact mem_biUnion.mpr ⟨j,by simp [hj],hj'⟩
    refine ((R.contract (P i)).mono hx).trans ((rank_biUnion _ V _).trans ?_)
    refine sum_le_sum fun j hj ↦ ?_
    have hq : Q j ⊆ P i := (mem_filter.mp hj).2 ▸ hsub j
    have h₁ := R.marginal hq (V j)
    have h₂ := R.contract_add (P i) (V j)
    have h₃ := R.contract_add (Q j) (V j)
    omega
  simp_rw [← Rank.contract_add]
  rw [sum_add_distrib,sum_add_distrib]
  omega

end Rota.Sage
