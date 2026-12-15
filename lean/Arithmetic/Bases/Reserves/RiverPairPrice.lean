import Arithmetic.Bases.Reserves.RiverPairExchange
import Arithmetic.Bases.Reserves.RiverChainPrice
/-!
# A distribution independent of the weights
-/
noncomputable section
namespace Rota.Girth.River.Pair
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}


abbrev Choice (M : Matroid α) (c : α → ι) (u v : α) (j : ι) :=
  {a : Set α × Set α // Both M c u v j a.1 a.2}

def budget (M : Matroid α) (c : α → ι) (n : ℕ) (i j : ι) (U : Set α) : ℕ :=
  (n - 3) * (gap M c U i + gap M c U j) + (n * rk M U - U.ncard)

def cost (a : Choice M c u v j) (U : Set α) : ℝ :=
  ↑(loss M a.val.1 U + loss M a.val.2 U)

def slack (n : ℕ) (i : ι) (a : Choice M c u v j) (U : Set α) : ℝ :=
  2 * (budget M c n i j U : ℝ) - cost a U * ((n - 2 : ℕ) : ℝ)

omit [Fintype ι] in
lemma Rainbow.loss_eq (h : Rainbow M c S) (U : Set α) :
    (loss M S U : ℝ) = (rk M U : ℝ) - ((S ∩ U).ncard : ℝ) := by
  have he := rk_mono M (show S ∩ U ⊆ U from inter_subset_right)
  rw [rk_of_indep (h.base.indep.subset inter_subset_left)] at he
  exact Nat.cast_sub he

lemma Data.expansion (h : Data M c n) (hn : 3 ≤ n) (i : ι)
    (a : Choice M c u v j) (U : Set α) :
    slack n i a U =
      4 * ((n - 2 : ℕ) : ℝ) * rk M U
      + ((n - 2 : ℕ) : ℝ) * (((a.val.1 ∩ U).ncard : ℝ) + (a.val.2 ∩ U).ncard)
      - 2 * ((n - 3 : ℕ) : ℝ) * (((fiber c i ∩ U).ncard : ℝ) + (fiber c j ∩ U).ncard)
      - 2 * U.ncard := by
  have hg : ∀ l, (gap M c U l : ℝ) = (rk M U : ℝ) - ((fiber c l ∩ U).ncard : ℝ) := by
    intro l
    rw [eq_sub_iff_add_eq,← Nat.cast_add,h.gap_eq]
  have hd : U.ncard ≤ n * rk M U := by
    have hv : ∑ i, (fiber c i ∩ U).ncard = U.ncard := by
      rw [Regular.count_all _ c]
      apply Finset.sum_congr rfl
      intro l _
      rw [Set.inter_comm]
      rfl
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun l _ ↦ h.gap_eq U l)
    rw [Finset.sum_add_distrib,hv,Finset.sum_const,Finset.card_univ,h.rows,smul_eq_mul] at hh
    omega
  unfold slack budget cost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd,hg,a.property.left.loss_eq,
    a.property.right.loss_eq,Nat.cast_sub hn,Nat.cast_sub (show 2 ≤ n by omega)]
  push_cast
  ring

omit [Fintype ι] in
lemma modular (S U V : Set α) :
    ((S ∩ (U ∪ V)).ncard : ℝ) + (S ∩ (U ∩ V)).ncard =
       ((S ∩ U).ncard : ℝ) + (S ∩ V).ncard := by
  have he : (S ∩ U) ∩ (S ∩ V) = S ∩ (U ∩ V) := by ext; simp; tauto
  rw [← he,inter_union_distrib_left]
  exact_mod_cast ncard_union_add_ncard_inter (S ∩ U) (S ∩ V)

lemma Data.submodular (h : Data M c n) (hn : 3 ≤ n) (i : ι)
    (a : Choice M c u v j) : Prices.Submodular (slack n i a) := by
  intro U V
  simp only [h.expansion hn]
  have hh : (rk M (U ∩ V) : ℝ) + rk M (U ∪ V) ≤ (rk M U : ℝ) + rk M V := by
    exact_mod_cast Power.submodular M U V
  have he : ((U ∪ V).ncard : ℝ) + (U ∩ V).ncard = (U.ncard : ℝ) + V.ncard := by
    exact_mod_cast ncard_union_add_ncard_inter U V
  let x := ((n - 2 : ℕ) : ℝ)
  let y := ((n - 3 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  linarith only [mul_le_mul_of_nonneg_left hh hx,he,
    congrArg (fun z ↦ x * z) (modular a.val.1 U V),
    congrArg (fun z ↦ x * z) (modular a.val.2 U V),
    congrArg (fun z ↦ y * z) (modular (fiber c i) U V),
    congrArg (fun z ↦ y * z) (modular (fiber c j) U V)]

lemma Data.answer (h : Data M c n) (hn : 3 ≤ n) (hij : i ≠ j)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v) (w : α → ℝ) :
    ∃ A : Fin (n - 2) → Choice M c u v j, ∀ t, 0 ≤ ∑ z, slack n i (A z) (level w t) := by
  obtain ⟨A,B,hAB,hh⟩ := pair_exchange h hn hij hu hv hne w
  let R : Fin (n - 2) → Choice M c u v j := fun z ↦ ⟨(A z,B z),hAB z⟩
  refine ⟨R,?_⟩
  intro t
  let U := level w t
  have hh' : (∑ z, (loss M (A z) U + loss M (B z) U)) ≤ 2 * budget M c n i j U := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (hh t))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    unfold U
    omega
  have he : ∑ z, cost (R z) U ≤ 2 * (budget M c n i j U : ℝ) := by
    unfold cost R
    exact_mod_cast hh'
  unfold slack
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul,sub_nonneg,mul_comm _ (2 * _)]
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- A single probability law on the paired rainbow bases achieves the
same deficit estimate simultaneously for every subset of the ground set.
The cost is the sum of the two endpoint deficits. -/
theorem universal_pair (h : Data M c n) (hn : 3 ≤ n) (hij : i ≠ j)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v) :
    ∃ μ : Law (Choice M c u v j), ∀ U,
      μ.avg (fun a ↦ cost a U) * ((n - 2 : ℕ) : ℝ) ≤ 2 * (budget M c n i j U : ℝ) := by
  haveI : Nonempty (Fin (n - 2)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨μ,hμ⟩ := Prices.simultaneous (slack n i : Choice M c u v j → _)
    (h.submodular hn i) (h.answer hn hij hu hv hne)
  refine ⟨μ,?_⟩
  intro U
  have hh := hμ U
  unfold slack at hh
  rw [Law.avg_sub, Law.avg_const, Law.avg_mul_const,sub_nonneg] at hh
  exact hh

end Rota.Girth.River.Pair
