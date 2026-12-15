import Arithmetic.Bases.RepeatedPoints.RotaFullDraw

/-! Every active block receives enough offers, but no more flagged offers
than its available positions. The surplus will be discarded. -/

noncomputable section
open scoped Classical Rota.Full.Pick.Sampling
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

lemma gap_scale (P : Params n d L h k m) {a b : ℕ} (hab : a < b) :
    1000*((n:ℝ)/(k:ℝ)^b) ≤ (n:ℝ)/k^a := by
  have hk := P.rkp
  have hn := P.rnp
  have hu : 1000*(k:ℝ)^a ≤ k^b := by
    calc
      _ ≤ (k:ℝ)*k^a := mul_le_mul_of_nonneg_right P.rk (by positivity)
      _ = (k:ℝ)^(a+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ P.rk1 hab
  field_simp
  linarith only [hu]

lemma offer_bounds (P : Params n d L h k m) {b r f : ℕ} {x : ℝ}
    (hs : |(b:ℝ) - (n:ℝ)/k| ≤ 1)
    (he : |x - ((n:ℝ)/k + (n:ℝ)/k^4)| ≤ (n:ℝ)/k^9)
    (hr : |(r:ℝ) - x| ≤ (n:ℝ)/k^10)
    (hf : |(f:ℝ) - x/2| ≤ (n:ℝ)/k^10) :
    b ≤ r ∧ (r:ℝ) ≤ b + 3*((n:ℝ)/k^4) ∧ f ≤ b := by
  have h₁ := gap_scale P (by decide : 9 < 10)
  have h₂ := gap_scale P (by decide : 4 < 9)
  have h₃ := gap_scale P (by decide : 1 < 4)
  rw [pow_one] at h₃
  have h₄ : (1:ℝ) ≤ (n:ℝ)/k^10 := by
    have hk := P.rkp
    rw [le_div_iff₀ (by positivity), one_mul]
    exact P.rkp' (by decide)
  have hl : (b:ℝ) ≤ r := by
    linarith only [h₁,h₂,h₄,(abs_le.mp hs).2,(abs_le.mp he).1,(abs_le.mp hr).1]
  have hu : (f:ℝ) ≤ b := by
    linarith only [h₁,h₂,h₃,h₄,(abs_le.mp hs).1,(abs_le.mp he).2,(abs_le.mp hf).2]
  exact ⟨by exact_mod_cast hl,
    by linarith only [h₁,h₂,h₄,(abs_le.mp hs).1,(abs_le.mp he).2,(abs_le.mp hr).2],
    by exact_mod_cast hu⟩

variable (X : Config M B n d L h k m) (Y : Template X)

def load (i : ι) (z : Slot h) : ℝ :=
  ∑ p ∈ (X.eligible i).toFinset, slotMass X Y i p z

lemma load_close {i : ι} {r : Fin L} (hi : i ∈ X.A r) (z : Slot h) :
    |load X Y i z - ((n:ℝ)/k + (n:ℝ)/k^4)| ≤ (n:ℝ)/k^9 := by
  unfold load
  simp only [slotMass, ← Finset.mul_sum]
  rw [← rate_center X hi, ← mul_sub, abs_mul, abs_of_nonneg (rate_nonneg X i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((rate_le X i).trans (by norm_num))).trans
    (Y.active_load i z)

def Enough (g : Outcome ι β h) : Prop :=
  ∀ i s, s ∈ X.free i →
    X.size s ≤ (raw X g i (slot s)).ncard ∧
    ((raw X g i (slot s)).ncard:ℝ) ≤ X.size s + 3*((n:ℝ)/k^4) ∧
    (flag X g i (slot s)).ncard ≤ X.size s

lemma offers_often :
    Often (Law.indep (draw X Y)) n 1 (fun g ↦ ∀ i z,
      |((raw X g i z).ncard:ℝ) - load X Y i z| ≤ (n:ℝ)/k^10) := by
  have H := countAt X.par (draw X Y) (fun e : ι × Slot h ↦ X.eligible e.1)
    (fun e p ↦ (e.1,p)) (fun e _ ↦ offers e.2)
    (fun _ _ _ h ↦ congrArg Prod.snd h)
    (card_two X.par (row_card X) (slot_card X) (by decide)) (fun e ↦ X.elig_le e.1)
  refine H.mono fun g hg i z ↦ ?_
  have h := hg (i,z)
  simp only [prob_offers] at h
  exact h

lemma flag_often :
    Often (Law.indep (draw X Y)) n 1 (fun g ↦ ∀ i z,
      |((flag X g i z).ncard:ℝ) - load X Y i z / 2| ≤ (n:ℝ)/k^10) := by
  have H := countAt X.par (draw X Y) (fun e : ι × Slot h ↦ X.eligible e.1)
    (fun e p ↦ (e.1,p)) (fun e _ a ↦ a = some (e.2,true))
    (fun _ _ _ h ↦ congrArg Prod.snd h)
    (card_two X.par (row_card X) (slot_card X) (by decide)) (fun e ↦ X.elig_le e.1)
  refine H.mono fun g hg i z ↦ ?_
  have h := hg (i,z)
  simp only [prob_eq, draw, mass, ← Finset.sum_div] at h
  exact h

lemma enough_often : Often (Law.indep (draw X Y)) n 2 (Enough X) := by
  refine ((offers_often X Y).pair (flag_often X Y)).mono ?_
  rintro g ⟨hr,hf⟩ i s hi
  exact offer_bounds X.par (X.size_real s) (load_close X Y hi (slot s))
    (hr i (slot s)) (hf i (slot s))

end Rota.Full.Pick
