import Arithmetic.Bases.RepeatedPoints.RotaFullDraw

/-! Two further tests for the active label choices. The untouched labels
leave many flexible candidates for each pair of slots. The sampled weight
at each passive block is close to the same fraction of the eligible weight. -/

noncomputable section
open scoped Classical Rota.Full.Pick.Sampling
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

lemma pair_margin (P : Params n d L h k m) {a c : ℕ} {u : ℝ}
    (ha : n ≤ L^4*a) (hu : u ≤ 1/2)
    (hc : |(c:ℝ) - (a:ℝ)*(1-u)| ≤ (n:ℝ)/k^10) : n ≤ L^5*c := by
  have hk := P.rkp
  have h₁ : 4*(n:ℝ)/k^10 ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have hh : 4*n ≤ a*k^10 := by
      calc
        _ ≤ 4*(L^4*a) := Nat.mul_le_mul_left _ ha
        _ = a*(4*L^4) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by
          have hl := P.clo (q:=4) (by decide)
          exact (show 4*L^4 ≤ k by omega).trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
    exact_mod_cast hh
  have h₂ : (a:ℝ) ≤ 4*c := by
    have h₃ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a : (0:ℝ) ≤ a)
    rw [mul_div_assoc] at h₁
    linarith only [h₁,h₃,(abs_le.mp hc).1]
  have h₂' : a ≤ 4*c := by exact_mod_cast h₂
  calc
    _ ≤ L^4*a := ha
    _ ≤ L^4*(4*c) := Nat.mul_le_mul_left _ h₂'
    _ ≤ L^4*(L*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := P.Llo; omega))
    _ = _ := by ring

lemma sum_selected (S : Set β) (P : β → Prop) (f : β → ℝ) :
    (∑ p ∈ S.toFinset, bit (P p)*f p) = ∑ p ∈ {p ∈ S | P p}.toFinset, f p := by
  have h : {p ∈ S | P p}.toFinset = S.toFinset.filter P := by ext; simp
  rw [h,Finset.sum_filter]
  simp [bit,ite_mul]

variable (X : Config M B n d L h k m) (Y : Template X)

def candidates (i : ι) (s t : Block L h) : Set β :=
  {p ∈ X.base i | flexible X Y.S p s ∧ flexible X Y.S p t}

lemma candidates_many (i : ι) (s t : Block L h) :
    n ≤ L^4*(candidates X Y i s t).ncard := by
  have hd : candidates X Y i s t =
      {p ∈ X.base i | X.smallPoint p ∧ slot s ∈ Y.S p ∧ slot t ∈ Y.S p} := by
    ext p
    simp [candidates,flexible,and_assoc,and_left_comm]
  rw [hd]
  exact Y.pairs i _ _

def ManyPairs (g : Outcome ι β h) : Prop :=
  ∀ i s t, n ≤ L^5*{p ∈ candidates X Y i s t | g (i,p) = none}.ncard

lemma many_pairs_often :
    Often (Law.indep (draw X Y)) n 1 (ManyPairs X Y) := by
  let T (e : ι × Block L h × Block L h) := candidates X Y e.1 e.2.1 e.2.2
  have ht (e) : (T e).ncard ≤ n :=
    (ncard_le_ncard (show T e ⊆ X.base e.1 from fun _ hp ↦ hp.1)).trans (X.base_le e.1)
  have H := countAt X.par (draw X Y) T (fun e p ↦ (e.1,p)) (fun _ _ a ↦ a = none)
    (fun _ _ _ h ↦ congrArg Prod.snd h)
    (card_two X.par (row_card X) (card_prod_small (block_card X) (block_card X)) (by decide)) ht
  refine H.mono fun g hg i s t ↦ ?_
  have h := hg (i,s,t)
  simp only [prob_none, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h
  exact pair_margin X.par (candidates_many X Y i s t) (rate_le X i) h

def Tracks (g : Outcome ι β h) : Prop :=
  ∀ i, ∀ s ∈ X.passive i,
    |(∑ p ∈ (chosen X g i).toFinset, Y.w i p s) -
      rate X i * ∑ p ∈ (X.eligible i).toFinset, Y.w i p s| ≤ (n:ℝ)/k^10

lemma tracks_often : Often (Law.indep (draw X Y)) n 1 (Tracks X Y) := by
  let f (e : ι × Block L h) (j : ι × β) (a : Roll h) :=
    bit (a ≠ none) * Y.w e.1 j.2 e.2
  have hf (e : ι × Block L h) (p : β) (hp : p ∈ X.eligible e.1) (a : Roll h) :
      0 ≤ f e (e.1,p) a ∧ f e (e.1,p) a ≤ 1 := by
    by_cases he : e.2 ∈ X.passive e.1
    · obtain ⟨h₀,h₁⟩ := bound_weight X Y (X.eligible_sub _ hp) he
      exact ⟨mul_nonneg (bit_nonneg _) h₀,
        (mul_le_of_le_one_left h₀ (bit_le_one _)).trans (h₁.trans (weight_le_one X.par))⟩
    · simp [f,Y.w_zero _ _ _ he]
  have H := testAt X.par (draw X Y) (fun e : ι × Block L h ↦ X.eligible e.1)
    (fun e p ↦ (e.1,p)) f (fun _ _ _ h ↦ congrArg Prod.snd h)
    (card_two X.par (row_card X) (block_card X) (by decide)) (fun e ↦ X.elig_le e.1) hf
  refine H.mono fun g hg i s _hs ↦ ?_
  have h := hg (i,s)
  have he (p : β) : (draw X Y (i,p)).avg (f (i,s) (i,p)) = rate X i * Y.w i p s := by
    unfold f
    rw [Law.avg_mul_const]
    exact congrArg (fun r ↦ r * Y.w i p s) (prob_used X Y (i,p))
  simp only [he, ← Finset.mul_sum] at h
  unfold chosen
  simp only [f] at h
  rw [sum_selected (X.eligible i) (fun p ↦ g (i,p) ≠ none) (fun p ↦ Y.w i p s)] at h
  simpa only [← Set.toFinite_toFinset] using h

lemma tracks_steady {g : Outcome ι β h} (ht : Tracks X Y g) (i : ι) :
    X.steady Y.w i (chosen X g i) (tol n k L 180 + 2*((n:ℝ)/k^10)) := by
  intro s hs t ht'
  have h₁ := abs_le.mp (ht i s hs)
  have h₂ := abs_le.mp (ht i t ht')
  have hu := Y.steady_eligible i s hs t ht'
  rw [Finset.sum_sub_distrib] at hu ⊢
  have hb : |rate X i * ((∑ p ∈ (X.eligible i).toFinset, Y.w i p s) -
      ∑ p ∈ (X.eligible i).toFinset, Y.w i p t)| ≤ tol n k L 180 := by
    rw [abs_mul, abs_of_nonneg (rate_nonneg X i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((rate_le X i).trans (by norm_num))).trans hu
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2,(abs_le.mp hb).1],
    by linarith only [h₁.2,h₂.1,(abs_le.mp hb).2]⟩

end Rota.Full.Pick
