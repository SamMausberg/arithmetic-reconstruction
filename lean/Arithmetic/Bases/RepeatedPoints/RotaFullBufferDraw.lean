import Arithmetic.Bases.RepeatedPoints.RotaFullBufferBounds
import Arithmetic.Bases.RepeatedPoints.RotaFullDraw

/-! Buffer selection by independent coin tosses on row-point labels.
We control the supply in each row, the overall use of each point, and
the use of each point within every buffer group. Trimming preserves the
last two upper bounds. -/

noncomputable section
open scoped Classical Rota.Full.Pick.Sampling
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι E J : Type*} [Fintype β] [Fintype ι] [Fintype E] [Fintype J]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

def toss (P : Params n d L h k m) (_j : J) : Law Bool :=
  Law.coin (chance L k) (chance_nonneg _ _) (chance_le P)

lemma toss_test (P : Params n d L h k m) (T : E → Set ι) (u : E → ι → J)
    (hu : ∀ e, Function.Injective (u e)) (hE : Fintype.card E ≤ n^10)
    (ht : ∀ e, (T e).ncard ≤ n) :
    Often (Law.indep (toss P)) n 1 (fun g ↦ ∀ e,
      |({i ∈ T e | g (u e i) = true}.ncard:ℝ) - (T e).ncard * chance L k| ≤ (n:ℝ)/k^10) := by
  have H := countAt P (toss P) T u (fun _ _ x ↦ x = true) hu hE ht
  refine H.mono fun g hg e ↦ ?_
  have h := hg e
  simp only [prob_eq, toss, Law.coin, if_true, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card'] at h
  exact h

variable (X : Config M B n d L h k m) (Y : Template X) (Z : Action β ι L h)

def available (i : ι) : Set β :=
  {p ∈ X.base i | Z i p = none ∧ flexible X Y.S p (X.buffer i)}

def occurrence (B : ι → Set β) (p : β) : Set ι := {i | p ∈ B i}

def byBuffer (p : β) (s : Block L h) : Set ι :=
  {i | X.buffer i = s ∧ p ∈ B i}

def tested (g : ι × β → Bool) (p : β) (S : Set ι) : Set ι :=
  {i ∈ S | g (i,p) = true}

structure BufferChoice (g : ι × β → Bool) (Q : ι → Set β) : Prop where
  subset : ∀ i, Q i ⊆ {p ∈ available X Y Z i | g (i,p) = true}
  size : ∀ i, (X.fixed i).ncard + (Q i).ncard = X.size (X.buffer i)
  total : ∀ p,
    |((tested g p (occurrence B p)).ncard:ℝ) - freq B p * chance L k| ≤ (n:ℝ)/k^10
  group : ∀ p s,
    |((tested g p (byBuffer X p s)).ncard:ℝ) - (byBuffer X p s).ncard * chance L k| ≤ (n:ℝ)/k^10

lemma buffer_sample (ha : Active X Y Z) :
    ∃ g Q, BufferChoice X Y Z g Q := by
  have hrow := toss_test X.par (available X Y Z) (fun i p ↦ (i,p))
    (fun _ _ _ h ↦ congrArg Prod.snd h)
    ((row_card X).trans (Nat.pow_le_pow_right X.par.npos (by decide)))
    (fun i ↦ (ncard_le_ncard (show available X Y Z i ⊆ X.base i from
      fun _ hp ↦ hp.1)).trans (X.base_le i))
  have hall := toss_test X.par (occurrence B) (fun p i ↦ (i,p))
    (fun _ _ _ h ↦ congrArg Prod.fst h)
    (X.input.cols.trans (Nat.pow_le_pow_right X.par.npos (by decide))) X.freq_le
  have hg := toss_test X.par (fun e : β × Block L h ↦ byBuffer X e.1 e.2)
    (fun e i ↦ (i,e.1)) (fun _ _ _ h ↦ congrArg Prod.fst h)
    (card_two X.par X.input.cols (block_card X) (by decide))
    (fun e ↦ (ncard_bound _).trans_eq X.input.rows)
  obtain ⟨g,_,hr,ht,hs⟩ := (hrow.pair (hall.pair hg)).pick (by have := X.par.nbig; omega)
  have enough (i) : X.size (X.buffer i) - (X.fixed i).ncard ≤
      {p ∈ available X Y Z i | g (i,p) = true}.ncard := by
    have hu : n ≤ L^5*(available X Y Z i).ncard := by
      simpa only [available, and_self] using ha.pair i (X.buffer i) (X.buffer i)
    exact (Nat.sub_le _ _).trans (enough_buffer X.par hu (size_upper X _) (hr i))
  choose Q hQ hq using fun i ↦ Set.exists_subset_card_eq (enough i)
  refine ⟨g,Q,hQ,?_,ht,fun p s ↦ hs (p,s)⟩
  intro i
  rw [hq, Nat.add_sub_of_le (fixed_fit X.par (X.fixed_small i) (size_lower X _))]

end Rota.Full.Pick
