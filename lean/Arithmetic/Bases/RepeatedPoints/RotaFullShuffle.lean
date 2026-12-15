import Arithmetic.Bases.RepeatedPoints.RotaFullMenu

/-! Choosing the random block lists with uniform coverage. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth Equiv

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

structure Fair (X : Config M B n d L h k m) (g : Shuffle β h) : Prop where
  load : ∀ i, ∀ z : Slot h,
    |(∑ p ∈ (X.eligible i).toFinset, bit (z ∈ X.menu g p) / (X.menu g p).ncard)
       - ((X.eligible i).ncard:ℝ)/(2*h)| ≤ (n:ℝ)/k^9
  pairs : ∀ i, ∀ z u : Slot h,
    n ≤ L^4 * {p ∈ X.base i | X.smallPoint p ∧ z ∈ X.menu g p ∧ u ∈ X.menu g p}.ncard
  variation : ∀ i (S : Set β), S = X.base i \ ultra B n L ∨ S = X.eligible i →
    ∀ z t : Slot h, |∑ p ∈ S.toFinset, (X.price p z (g p) - X.price p t (g p))| ≤
      2*((n:ℝ)/k^10)

namespace Config
variable (X : Config M B n d L h k m)

local instance (priority:=high) slotDec' (h : ℕ) : DecidableEq (Slot h) :=
  fun _ _ => Classical.propDecidable _

def randomMenu (β : Type*) [Fintype β] (h : ℕ) : Law (Shuffle β h) :=
  Law.indep (fun _ : β ↦ Permute.law (Slot h))

include X in
lemma slot_le : Fintype.card (Slot h) ≤ n := by
  rw [card_slot]
  refine le_trans ?_ X.par.kn
  rw [← X.par.blocks]
  apply Nat.mul_le_mul_right
  have := X.par.Lpos
  omega

private lemma menu_load : Often (randomMenu β h) n 1 (fun g ↦
    ∀ i, ∀ z : Slot h,
      |(∑ p ∈ (X.eligible i).toFinset, bit (z ∈ X.menu g p) / (X.menu g p).ncard)
         - ((X.eligible i).ncard:ℝ)/(2*h)| ≤ (n:ℝ)/k^9) := by
  letI : Nonempty (Slot h) :=
    Fintype.card_pos_iff.mp (by rw [card_slot]; have := X.par.hpos; omega)
  let f (e : ι × Slot h) (p : β) (σ : Perm (Slot h)) :=
    bit (σ e.2 ∈ X.freeSet p) / (X.freeSet p).ncard
  have hpos (p : β) : 1 ≤ ((X.freeSet p).ncard:ℝ) := by
    exact_mod_cast (show 1 ≤ (X.freeSet p).ncard by have := X.free_two p; omega)
  have he (e : ι × Slot h) (p : β) :
      (Permute.law (Slot h)).avg (f e p) = 1/(2*(h:ℝ)) := by
    have hp : (0:ℝ) < (X.freeSet p).ncard := lt_of_lt_of_le zero_lt_one (hpos p)
    unfold f
    simp only [div_eq_mul_inv, Law.avg_mul_const]
    change (Permute.law (Slot h)).prob (fun σ ↦ σ e.2 ∈ X.freeSet p) * _ = _
    rw [Permute.one_hit,card_slot,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have hE : Fintype.card (ι × Slot h) ≤ n^10 := by
    rw [Fintype.card_prod, X.input.rows]
    refine le_trans (Nat.mul_le_mul_left _ X.slot_le) ?_
    rw [← sq]
    exact Nat.pow_le_pow_right X.par.npos (by decide)
  have hf (e : ι × Slot h) (p : β) (σ : Perm (Slot h)) : 0 ≤ f e p σ ∧ f e p σ ≤ 1 :=
    ⟨div_nonneg (bit_nonneg _) (by positivity), (div_le_one
      (lt_of_lt_of_le zero_lt_one (hpos p))).mpr ((bit_le_one _).trans (hpos p))⟩
  have ht := Often.test X.par (fun _ : β ↦ Permute.law (Slot h))
    (fun e : ι × Slot h ↦ X.eligible e.1) f hE (fun e ↦ X.elig_le _) (fun e p _ ↦ hf e p)
  refine ht.mono fun g hg i z ↦ ?_
  have hu := hg (i,z)
  simp only [he, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card',
    ← mul_div_assoc, mul_one] at hu
  simp only [X.menu_size]
  exact hu.trans (div_le_div_of_nonneg_left (by positivity)
    (by have := X.par.kpos; positivity) (pow_le_pow_right₀ X.par.rk1 (by decide)))

def candidates (i : ι) : Set β := {p ∈ X.base i | X.smallPoint p}

private lemma menu_pairs : Often (randomMenu β h) n 1 (fun g ↦
    ∀ i, ∀ z u : Slot h, n ≤ L^4 *
      {p ∈ X.base i | X.smallPoint p ∧ z ∈ X.menu g p ∧ u ∈ X.menu g p}.ncard) := by
  let T (e : ι × Slot h × Slot h) := X.candidates e.1
  let f (e : ι × Slot h × Slot h) (p : β) (σ : Perm (Slot h)) :=
    σ e.2.1 ∈ X.freeSet p ∧ σ e.2.2 ∈ X.freeSet p
  have hE : Fintype.card (ι × Slot h × Slot h) ≤ n^10 := by
    rw [Fintype.card_prod,Fintype.card_prod,X.input.rows]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul X.slot_le X.slot_le)).trans ?_
    rw [← sq,← pow_succ']
    exact Nat.pow_le_pow_right X.par.npos (by decide)
  have hT (e : ι × Slot h × Slot h) : (T e).ncard ≤ n :=
    (Set.ncard_le_ncard (Set.sep_subset _ _)).trans (X.base_le _)
  have ht := Often.count X.par (fun _ : β ↦ Permute.law (Slot h)) T f hE hT
  refine ht.mono fun g hg i z u ↦ ?_
  let e : ι × Slot h × Slot h := (i,z,u)
  let U := {p ∈ T e | f e p (g p)}
  have hu := (abs_le.mp (hg e)).1
  have hprob : (T e).ncard * (1 / (128*(L:ℝ)^2)) ≤
      ∑ p ∈ (T e).toFinset, (Permute.law (Slot h)).prob (f e p) := by
    have h := Finset.sum_le_sum (s:=(T e).toFinset) (fun p _ ↦ X.pair_prob p z u)
    rw [Finset.sum_const,nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h
    exact h
  have hL := X.par.rLp
  have hk := X.par.rkp
  have hlarge : (n:ℝ) ≤ (10:ℝ)^122 * (T e).ncard := by exact_mod_cast X.ordinary_many i
  have hnum : 256*(10:ℝ)^122 ≤ L := le_trans (by norm_num) X.par.Lcast
  have hmass : 2*(n:ℝ)/(L:ℝ)^4 ≤ (T e).ncard * (1 / (128*(L:ℝ)^2)) := by
    have hpow := hnum.trans (show (L:ℝ) ≤ (L:ℝ)^2 by nlinarith only [X.par.rL])
    field_simp
    linarith only [hlarge, mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ ((T e).ncard:ℝ) by positivity)]
  have herr : (n:ℝ)/k^10 ≤ (n:ℝ)/(L:ℝ)^4 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((X.par.rlp (by decide)).trans (by simpa using pow_le_pow_right₀ X.par.rk1 (show 1 ≤ 10 by decide)))
  have hgoal : (n:ℝ)/(L:ℝ)^4 ≤ U.ncard := by
    rw [mul_div_assoc] at hmass
    change -((n:ℝ)/k^10) ≤ (U.ncard:ℝ) - ∑ p ∈ (T e).toFinset,
      (Permute.law (Slot h)).prob (f e p) at hu
    linarith only [hu,hmass,hprob,herr]
  have heq : U = {p ∈ X.base i | X.smallPoint p ∧ z ∈ X.menu g p ∧ u ∈ X.menu g p} := by
    ext p
    exact and_assoc
  rw [← heq, Nat.mul_comm]
  exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < (L:ℝ)^4)).mp hgoal

private lemma menu_variation : Often (randomMenu β h) n 1 (fun g ↦
    ∀ i (S : Set β), S = X.base i \ ultra B n L ∨ S = X.eligible i →
      ∀ z t : Slot h, |∑ p ∈ S.toFinset, (X.price p z (g p) - X.price p t (g p))| ≤
        2*((n:ℝ)/k^10)) := by
  let T (e : ι × Bool × Slot h) :=
    if e.2.1 then X.eligible e.1 else X.base e.1 \ ultra B n L
  let f (e : ι × Bool × Slot h) (p : β) := X.price p e.2.2
  have hE : Fintype.card (ι × Bool × Slot h) ≤ n^10 := by
    rw [Fintype.card_prod,Fintype.card_prod,X.input.rows,Fintype.card_bool]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (show 2 ≤ n by have := X.par.nbig; omega) X.slot_le)).trans ?_
    rw [← sq,← pow_succ']
    exact Nat.pow_le_pow_right X.par.npos (by decide)
  have hT (e : ι × Bool × Slot h) : (T e).ncard ≤ n := by
    unfold T
    split
    · exact X.elig_le _
    exact (Set.ncard_le_ncard diff_subset).trans (X.base_le _)
  have ht := Often.test X.par (fun _ : β ↦ Permute.law (Slot h)) T f hE hT
    (fun e p _ ↦ X.price_range p _)
  refine ht.mono fun g hg i S hS z t ↦ ?_
  obtain ⟨a,ha⟩ : ∃ a : Bool, S = if a then X.eligible i else X.base i \ ultra B n L := by
    rcases hS with hS | hS
    · exact ⟨false,hS⟩
    exact ⟨true,hS⟩
  have h1 := hg (i,a,z)
  have h2 := hg (i,a,t)
  simp only [T,f,← ha] at h1 h2
  simp_rw [X.price_mean _ z t] at h1
  rw [Finset.sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2],
    by linarith only [(abs_le.mp h2).1,(abs_le.mp h1).2]⟩

theorem fair : ∃ g : Shuffle β h, Fair X g := by
  obtain ⟨g,_,h1,h2,h3⟩ :=
    (X.menu_load.pair (X.menu_pairs.pair X.menu_variation)).pick (by have := X.par.nbig; omega)
  exact ⟨g,h1,h2,h3⟩

end Config
end Rota.Full
