import Arithmetic.Bases.RepeatedPoints.RotaFullScale
import Arithmetic.Bases.RepeatedPoints.RotaFullPerm
import Mathlib.Algebra.BigOperators.Field

/-! Small failure probabilities and joint hits in a random slot set. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {n d L h k m r t : ℕ} {Ω I E : Type*}
  [Fintype Ω] [Fintype I] [Fintype E]

def Often (μ : Law Ω) (n r : ℕ) (P : Ω → Prop) : Prop :=
  μ.prob (fun x ↦ ¬ P x) ≤ (r:ℝ)/n

namespace Often
variable {μ : Law Ω} {P Q : Ω → Prop}

theorem mono (h : Often μ n r P) (f : ∀ x, P x → Q x) : Often μ n r Q :=
  (μ.prob_mono (P := fun x ↦ ¬ Q x) fun x hq hp ↦ hq (f x hp)).trans h

theorem pair (hp : Often μ n r P) (hq : Often μ n t Q) :
    Often μ n (r+t) (fun x ↦ P x ∧ Q x) := by
  unfold Often at *
  rw [Nat.cast_add, add_div]
  refine le_trans ?_ (le_trans (μ.prob_or_le (fun x ↦ ¬P x) (fun x ↦ ¬Q x))
    (add_le_add hp hq))
  exact μ.prob_mono fun _ h ↦ not_and_or.mp h

theorem pick (h : Often μ n r P) (hr : r < n) : ∃ x, 0 < μ.mass x ∧ P x := by
  have hn : 0 < n := by omega
  have hx : (r:ℝ)/n < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hr
  simpa using exists_of_prob_lt_one μ (fun x ↦ ¬ P x) (lt_of_le_of_lt h hx)

theorem test (X : Params n d L h k m) (ν : I → Law Ω) (T : E → Set I)
    (f : E → I → Ω → ℝ)
    (hE : Fintype.card E ≤ n^10) (hT : ∀ e, (T e).ncard ≤ n)
    (hf : ∀ e, ∀ i ∈ T e, ∀ x, 0 ≤ f e i x ∧ f e i x ≤ 1) :
    Often (Law.indep ν) n 1 (fun g ↦ ∀ e,
      |(∑ i ∈ (T e).toFinset, f e i (g i)) - ∑ i ∈ (T e).toFinset,
        (ν i).avg (f e i)| ≤ (n:ℝ)/k^10) := by
  unfold Often
  simp only [not_forall,not_le,Nat.cast_one, ← Finset.sum_sub_distrib]
  refine le_trans ((Law.indep ν).prob_exists_le _) ?_
  have hk := X.kbig
  refine le_trans (Finset.sum_le_sum ?_)
    (poly_sum (fun e ↦ (T e).ncard) (by omega : 100 ≤ k) X.kpow hE hT)
  intro e _
  simp only [Set.ncard_eq_toFinset_card']
  exact indep_tail ν (T e).toFinset (f e) _ (fun i hi ↦ hf e i (mem_toFinset.mp hi))
    (by have := X.kpos; have := X.npos; positivity)

theorem count (X : Params n d L h k m) (ν : I → Law Ω) (T : E → Set I)
    (f : E → I → Ω → Prop)
    (hE : Fintype.card E ≤ n^10) (hT : ∀ e, (T e).ncard ≤ n) :
    Often (Law.indep ν) n 1 (fun g ↦ ∀ e,
      |({i ∈ T e | f e i (g i)}.ncard:ℝ) - ∑ i ∈ (T e).toFinset,
        (ν i).prob (f e i)| ≤ (n:ℝ)/k^10) := by
  have H := test X ν T (fun e i x ↦ bit (f e i x)) hE hT
    (fun _ _ _ _ ↦ ⟨bit_nonneg _,bit_le_one _⟩)
  refine H.mono fun g hg e ↦ ?_
  rw [← bit_sum]
  exact hg e

end Often

lemma card_prod_small {α β : Type*} [Fintype α] [Fintype β]
    (ha : Fintype.card α ≤ n^r) (hb : Fintype.card β ≤ n^t) :
    Fintype.card (α × β) ≤ n^(r+t) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul ha hb

namespace Permute
open Equiv

omit [Fintype I] in
private lemma hit_one (S : Set I) (i : I) :
    hit S ({i} : Finset I) = (fun σ ↦ σ i ∈ S) := by
  funext σ
  simp [hit]

omit [Fintype I] in
private lemma hit_two (S : Set I) (i j : I) :
    hit S (insert j ({i} : Finset I)) = (fun σ ↦ σ i ∈ S ∧ σ j ∈ S) := by
  funext σ
  simp [hit,and_comm]

lemma one_hit [Nonempty I] (S : Set I) (i : I) :
    (law I).prob (fun σ ↦ σ i ∈ S) = (S.ncard:ℝ) / (Fintype.card I:ℝ) := by
  have ht : (law I).prob (hit S (∅ : Finset I)) = 1 := by simp [hit, Law.prob]
  have h (j : I) :
      (law I).prob (hit S (insert j ∅)) = (law I).prob (fun σ ↦ σ i ∈ S) := by
    have h₁ := hit_perm S (∅ : Finset I) (Finset.notMem_empty j) i
    have h₂ := hit_perm S (∅ : Finset I) (Finset.notMem_empty i) j
    simpa [hit_one] using le_antisymm h₁ h₂
  have hs := hit_sum S (∅ : Finset I)
  rw [ht, one_mul] at hs
  rw [Finset.sum_congr rfl (fun j _ ↦ h j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [eq_div_iff (by positivity),mul_comm]
  exact hs

lemma two_hit [Nonempty I] (S : Set I) (i j : I) :
    ((S.ncard:ℝ)/(Fintype.card I:ℝ))*((S.ncard:ℝ)-1)/(Fintype.card I:ℝ) ≤
      (law I).prob (fun σ ↦ σ i ∈ S ∧ σ j ∈ S) := by
  let a := (law I).prob (fun σ ↦ σ i ∈ S)
  let b := (law I).prob (fun σ ↦ σ i ∈ S ∧ σ j ∈ S)
  have h (x : I) : (law I).prob (hit S (insert x {i})) ≤ b + if x = i then a else 0 := by
    by_cases hx : x = i
    · have hb : 0 ≤ b := (law I).const_le_avg fun _ ↦ bit_nonneg _
      rw [if_pos hx,hx]
      simp [hit_one,a,hb]
    have hx' : x ∉ ({i}:Finset I) := by simpa
    simpa only [hx,hit_two,b,if_false, add_zero] using hit_perm S {i} hx' j
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ ↦ h x)
  rw [hit_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hsum' : a * S.ncard ≤ Fintype.card I * b + a := by
    simpa [hit_one,a] using hsum
  rw [← one_hit S i,div_le_iff₀ (by positivity)]
  change a * _ ≤ b * _
  linarith only [hsum']

end Permute
end Rota.Full
