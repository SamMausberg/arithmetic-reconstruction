import Arithmetic.Readers.StorageAvailability

/-!
Adaptive converse in the absence of triple information. There is a
quantitative slack term given by the surviving conditional entropy loss.
All arguments use partial certificates with saturated budgets.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A : I → Submodule K V} {s : V → C → K} {T : I → V → C → Option K}

def halfEdge (j : Finset (I × I)) (i l : I) :=
  i ≠ l ∧ (i,l) ∉ j ∧ (l,i) ∉ j

lemma keep_edges (A : I → Submodule K V) (T : I → V → C → Option K)
    (j : Finset (I × I)) (c : C) :
    CompatibleEdges (keep A T j c) (halfEdge j) := by
  refine ⟨fun _ _ e => e.1,fun _ _ e => ⟨Ne.symm e.1,e.2.2,e.2.1⟩,?_⟩
  intro i l ne x a b
  exact ⟨ne,kept_off a ne b.1,kept_off b (Ne.symm ne) a.1⟩

lemma visits_aligned (p : ∀ i, Private (A i) s (T i)) (c : C) :
    Aligned A (storedLetter s c) (fun i => used (T i) c) :=
  ⟨fun i => (p i).visit_fixed c,fun i => (p i).letter_fixed c⟩

variable [Fintype I] [Fintype V] [Fintype K] [Fintype C]

lemma reader_visits (nt : NoTriple A) (p : ∀ i, Reader (A i) s (T i)) (c : C) :
    (∑ i, visits (used (T i) c)) ≤ 2 :=
  (visits_aligned (fun i => (p i).private) c).total_visits nt (fun i => (p i).uniform c)

variable [DecidableEq I]

def flagLoss (A : I → Submodule K V) (s : V → C → K)
    (T : I → V → C → Option K) (j : Finset (I × I)) (c : C) :=
  ∑ i, loss (sideCut A i j) (storedLetter s c) (keep A T j c i)

omit [Fintype C] in
lemma flagLoss_nonneg (A : I → Submodule K V) (s : V → C → K)
    (T : I → V → C → Option K) (j : Finset (I × I)) (c : C) :
    0 ≤ flagLoss A s T j c :=
  Finset.sum_nonneg (fun _ _ => loss_nonneg _ _ _)

lemma NoTriple.flag_cell (nt : NoTriple A) (p : ∀ i, Reader (A i) s (T i))
    {j : Finset (I × I)} (h : j ⊆ opposite j) (c : C) :
    flagCharge A s T j c + flagCharge A s T (opposite j) c +
      flagLoss A s T (opposite j) c / 2 ≤ 2 := by
  have a := keep_aligned (fun i => (p i).private) j c
  apply a.two_rates nt (keep_edges A T j c) (fun i => sideCut A i j)
    (fun i => sideCut A i (opposite j)) _ (keep_sliced h A T c)
  · intro i l ne x b g
    exact kept_off b ne g.1 (mem_opp.mpr (kept_off g (Ne.symm ne) b.1))
  · apply le_trans _ (reader_visits nt p c)
    exact Finset.sum_le_sum (fun i _ => visits_mono (fun _ hx => hx.1))
  · intro i l e
    exact sideCut_pair A (mem_opp.mpr e.2.2) e.1

theorem NoTriple.flag_bound (nt : NoTriple A) (p : ∀ i, Reader (A i) s (T i))
    {j : Finset (I × I)} (h : j ⊆ opposite j) :
    flagValue A j + flagValue A (opposite j) +
      (∑ c, flagLoss A s T (opposite j) c)/2 ≤ 2 * (Fintype.card C : ℝ) := by
  have a := Finset.sum_le_sum (s:=Finset.univ) fun c _ => nt.flag_cell p h c
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    div_eq_mul_inv,←Finset.sum_mul] at a
  have q := fun i => (p i).private
  linarith only [a,flag_kraft q j,flag_kraft q (opposite j)]

theorem NoTriple.flags (nt : NoTriple A) (p : ∀ i, Reader (A i) s (T i))
    {j : Finset (I × I)} (h : j ⊆ opposite j) :
    flagValue A j + flagValue A (opposite j) ≤ 2 * (Fintype.card C : ℝ) := by
  apply le_trans _ (nt.flag_bound p h)
  exact le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg (fun _ _ => flagLoss_nonneg _ _ _ _ _)) (by norm_num))

theorem NoTriple.reader_lower (nt : NoTriple A) (p : ∀ i, Reader (A i) s (T i)) :
    pairRate A ≤ Fintype.card C := by
  obtain ⟨j,h,pair⟩ := pair_certificate A
  linarith only [pair,nt.flags p h]

theorem NoTriple.reader_block_lower (nt : NoTriple A) {N : ℕ}
    {store : (Fin N → V) → C → K} {T : I → (Fin N → V) → C → Option K}
    (p : ∀ i, Reader (ExactStorage.block N (A i)) store (T i)) :
    (N : ℝ) * pairRate A ≤ Fintype.card C := by
  obtain ⟨j,h,pair⟩ := pair_certificate A
  have b := (nt.block N).flags p h
  rw [flag_block,flag_block,←mul_add,pair] at b
  linarith only [b]

end ExactStorage
end
