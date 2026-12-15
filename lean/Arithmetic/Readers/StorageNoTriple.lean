import Arithmetic.Readers.StoragePairRate

/-!
In the absence of a common observation at three different readers,
the pair-only rate is the exact optimum of the full program (2.7).
We first prove this directly for arbitrary finite sets of LP columns.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V I C : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every triple of distinct readers has trivial common observation. -/
def NoTriple (A : I → Submodule K V) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i ⊔ A j ⊔ A k = ⊤

variable {A : I → Submodule K V}

lemma NoTriple.block (p : NoTriple A) (N : ℕ) :
    NoTriple (fun i => ExactStorage.block N (A i)) := by
  intro i j k ne ni nj
  rw [block_sup,block_sup,p i j k ne ni nj,block_top]

lemma NoTriple.only_two (p : NoTriple A) {X : Submodule K V} (h : X ≠ ⊤)
    {i j k : I} (ne : i ≠ j) (a : A i ≤ X) (b : A j ≤ X) (c : A k ≤ X) :
    k = i ∨ k = j := by
  by_contra! n
  have q := sup_le (sup_le a b) c
  rw [p i j k ne (Ne.symm n.1) (Ne.symm n.2)] at q
  exact h (top_unique q)

variable [DecidableEq I] [Fintype I]

lemma pay_two {U : I → Prop} {w : ℝ} (hw : 0 ≤ w)
    (only : ∀ i j k, U i → U j → U k → i ≠ j → k = i ∨ k = j)
    (f g : I → ℝ) (off : ∀ i, ¬U i → f i = 0 ∧ g i = 0)
    (lo : ∀ i, f i ≤ w) (hi : ∀ i, g i ≤ w)
    (edge : ∀ i j, i ≠ j → U i → U j → f i + g j ≤ w) :
    (∑ i, f i) + (∑ i, g i) ≤ 2*w := by
  by_cases p : ∃ i, U i
  · obtain ⟨i,pi⟩ := p
    by_cases q : ∃ j, i ≠ j ∧ U j
    · obtain ⟨j,ne,pj⟩ := q
      have eq (a : I → ℝ) (ha : ∀ k, ¬U k → a k = 0) :
          (∑ k, a k) = a i + a j := by
        have v (k : I) : a k = (if k=i then a i else 0) + if k=j then a j else 0 := by
          by_cases ki : k=i
          · subst k; simp [ne]
          by_cases kj : k=j
          · subst k; simp [Ne.symm ne]
          have h : ¬U k := fun u => (only i j k pi pj u ne).elim ki kj
          simp [ha k h,ki,kj]
        conv_lhs => arg 2; ext k; rw [v k]
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [eq f (fun k h => (off k h).1),eq g (fun k h => (off k h).2)]
      linarith only [edge i j ne pi pj,edge j i (Ne.symm ne) pj pi]
    · have z (k : I) (h : k ≠ i) := off k (fun b => q ⟨k,Ne.symm h,b⟩)
      rw [Fintype.sum_eq_single i (fun k h => (z k h).1),
        Fintype.sum_eq_single i (fun k h => (z k h).2)]
      linarith only [lo i,hi i]
  · have z (i : I) := off i (fun u => p ⟨i,u⟩)
    simp only [fun i => (z i).1,fun i => (z i).2,Finset.sum_const_zero,zero_add]
    exact mul_nonneg (by norm_num) hw

variable [Fintype C] {w : C → ℝ} {U : I → C → Prop} {X : C → Submodule K V}

def due (w : C → ℝ) (U : I → C → Prop) (X : C → Submodule K V)
    (A : I → Submodule K V) (s : Finset (I × I)) (c : C) (i : I) :=
  if lpNeed (U i) X (sideCut A i s) c then w c else 0

omit [Fintype I] [Fintype C] in
lemma due_le (hw : ∀ c, 0 ≤ w c) (s : Finset (I × I)) (c : C) (i : I) :
    due w U X A s c i ≤ w c := by
  unfold due
  split
  · exact le_rfl
  · exact hw _

omit [Fintype I] in
lemma due_zero (rows : ∀ i, LPRow w (U i) X (A i)) {i j : I}
    (ne : i ≠ j) {s : Finset (I × I)} (he : (i,j) ∈ s)
    {c : C} (p : U i c) (q : U j c) : due w U X A s c i = 0 := by
  have e : sideCut A i s ≤ X c :=
    (sideCut_pair A he ne).trans (sup_le ((rows i).included c p) ((rows j).included c q))
  exact if_neg (fun a => a.2 e)

lemma NoTriple.pay (p : NoTriple A) (rows : ∀ i, LPRow w (U i) X (A i))
    (hw : ∀ c, 0 ≤ w c) (s : Finset (I × I)) (c : C) :
    (∑ i, due w U X A s c i) + (∑ i, due w U X A (opposite s) c i) ≤ 2*w c := by
  by_cases xt : X c = ⊤
  · simp only [due,lpNeed,xt,le_top,not_true_eq_false,and_false,if_false,
      Finset.sum_const_zero,zero_add]
    exact mul_nonneg (by norm_num) (hw c)
  refine pay_two (U:=fun i => U i c) (hw c) (fun i j k a b d ne =>
      p.only_two xt ne ((rows i).included c a) ((rows j).included c b)
        ((rows k).included c d)) _ _ ?_ (due_le hw _ c) (due_le hw _ c) ?_
  · intro i hi
    simp [due,lpNeed,hi]
  · intro i j ne a b
    by_cases e : (i,j) ∈ s
    · rw [due_zero rows ne e a b,zero_add]
      exact due_le hw _ _ _
    · have eo : (j,i) ∈ opposite s := mem_opp.mpr e
      rw [due_zero rows (Ne.symm ne) eo b a,add_zero]
      exact due_le hw _ _ _

lemma due_bound (rows : ∀ i, LPRow w (U i) X (A i)) (s : Finset (I × I)) :
    flagValue A s ≤ ∑ c, ∑ i, due w U X A s c i := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ => (rows i).quota _)

variable [FiniteDimensional K V]

theorem NoTriple.lp_bound (p : NoTriple A) (rows : ∀ i, LPRow w (U i) X (A i))
    (hw : ∀ c, 0 ≤ w c) : pairRate A ≤ ∑ c, w c := by
  obtain ⟨j,_,v⟩ := pair_certificate A
  have a := add_le_add (due_bound rows j) (due_bound rows (opposite j))
  rw [v,← Finset.sum_add_distrib] at a
  have b := a.trans (Finset.sum_le_sum (fun c _ => p.pay rows hw j c))
  rw [←Finset.mul_sum] at b
  linarith only [b]

theorem NoTriple.lp (p : NoTriple A) :
    IsLeast {r : ℝ | ∃ z : Finset I → ℝ, TypeLP A z ∧ r = ∑ t, z t} (pairRate A) := by
  constructor
  · obtain ⟨z,hz,q⟩ := pair_lp_upper A
    exact ⟨z,hz,le_antisymm (p.lp_bound hz.row hz.nonneg) q⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact p.lp_bound hz.row hz.nonneg

end ExactStorage
end
