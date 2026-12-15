import Arithmetic.Bases.RepeatedPoints.RotaFullCutPool

/-! Simultaneous lower bounds on flagged labels outside every relevant cut.
Grouping cuts by their exact loss permits use of the cut count. Retaining
all these flagged labels then gives the requested spread condition. -/

noncomputable section
open scoped Classical Rota.Full.Pick.Sampling
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
    (X : Config M B n d L h k m) (Y : Template X)

def redCut (s : Block L h) (G : Set β) (g : Outcome ι β h) : Prop :=
  (exterior X s G).ncard ≤ 4*k*{x ∈ exterior X s G | g x = some (slot s,true)}.ncard

def GoodCuts (g : Outcome ι β h) : Prop :=
  ∀ s G, Closed M G → G ⊆ X.F s.1.1 → required X Y s ⊆ G →
    0 < drop X s G → redCut X s G g

lemma red_tail (s : Block L h) (z : ℕ) (hz : n/k^8 ≤ z)
    (G : bucket X Y s z) :
    (Law.indep (draw X Y)).prob (fun g ↦ ¬ redCut X s G g) ≤ cutError k z := by
  have he : (exterior X s G).ncard = z := (exterior_card X s G).trans G.property.2.2.2
  have hp : 0 < (exterior X s G).ncard := by
    rw [he]
    exact (cut_width X.par).1.trans_le hz
  have hf (x) (hx : x ∈ exterior X s G) :
      1/(2*(k:ℝ)) ≤ (draw X Y x).prob (fun a ↦ a = some (slot s,true)) := by
    obtain ⟨hi,_,hs,_⟩ := exterior_info X Y G.property.2.2.1 hx
    rw [prob_eq]
    change 1/(2*(k:ℝ)) ≤ slotMass X Y x.1 x.2 (slot s) / 2
    exact flagged_lower X Y hi hs
  have ht := flag_tail (draw X Y) (exterior X s G) (fun _ a ↦ a = some (slot s,true))
    X.par.kpos hp hf
  unfold redCut
  exact ht.trans_eq (congrArg (cutError k) he)

lemma often_cuts (cut : CutAssertion β ι) :
    Often (Law.indep (draw X Y)) n 1 (GoodCuts X Y) := by
  let E := Block L h × Fin (n^4)
  let Q (e : E) (g : Outcome ι β h) :=
    n/k^8 ≤ e.2.val → ∀ G : bucket X Y e.1 e.2.val, redCut X e.1 G g
  have hc : Fintype.card E ≤ n^10 :=
    card_two X.par (block_card X) (Fintype.card_fin (n^4)).le (by decide)
  have hw := cut_width X.par
  have hq (e : E) :
      (Law.indep (draw X Y)).prob (fun g ↦ ¬ Q e g) ≤ 1/(n:ℝ)^11 := by
    by_cases hz : n/k^8 ≤ e.2.val
    · simp only [Q,hz,true_implies]
      exact union_cuts X.par (Law.indep (draw X Y)) (fun G : bucket X Y e.1 e.2.val ↦ redCut X e.1 G)
        hw.1 hz hw.2.2 (bucket_card X Y cut _ _ hz) (red_tail X Y _ _ hz)
    · simp only [Q,hz,false_implies,not_true,Law.prob,bit, if_false,Law.avg_const]
      positivity
  refine (often_all _ Q X.par.npos hc hq).mono ?_
  intro g hg s G hG hf hv hr
  let z : Fin (n^4) := ⟨loss (sources X s) G, exterior_lt X s G⟩
  have hz : n/k^8 ≤ z.val :=
    (Nat.le_mul_of_pos_right _ hr).trans (cut_bounds X Y s G hG hf hv).1
  exact hg (s,z) hz ⟨G,hG,hf,hv,rfl⟩

def Retains (g : Outcome ι β h) (Z : Action β ι L h) : Prop :=
  ∀ i s, s ∈ X.free i → ∀ p ∈ flag X g i (slot s), Z i p = some s

lemma red_outside {g : Outcome ι β h} {Z : Action β ι L h}
    (hz : Retains X g Z) (s : Block L h) (G : Set β) (hv : required X Y s ⊆ G) :
    {x ∈ exterior X s G | g x = some (slot s,true)}.ncard ≤
      outside (fun i ↦ placed B Z i s) (X.A s.1.1) G := by
  rw [← labels_outside]
  refine ncard_le_ncard ?_
  rintro x ⟨hx,hr⟩
  obtain ⟨hi,hp,_,hg⟩ := exterior_info X Y hv hx
  simp only [labels,mem_setOf_eq,if_pos hi]
  exact ⟨⟨X.base_sub _ (X.eligible_sub _ hp),hz x.1 s hi x.2 ⟨hp,hr⟩⟩,hg⟩

lemma spread_of_flags {g : Outcome ι β h} {Z : Action β ι L h}
    (hz : Retains X g Z) (hc : GoodCuts X Y g) : cutGoal X Y Z := by
  intro s G hg hf hv
  by_cases hr : 0 < drop X s G
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by have := X.par.kpos; positivity)
    have h₁ := (cut_bounds X Y s G hg hf hv).2
    rw [← exterior_card] at h₁
    exact (h₁.trans (hc s G hg hf hv hr)).trans
      (Nat.mul_le_mul_left _ (red_outside X Y hz s G hv))
  · have he : rk M (X.F s.1.1) - rk M G = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt hr)
    simp [he]

end Rota.Full.Pick
