import Arithmetic.Bases.RepeatedPoints.RotaFullLabel

/-! Independent offers of active labels. Eligible labels in a row have
the same chance of being offered. Each offered label picks a uniform slot
from its list and carries an independent fair flag. Flagged offers will be
preserved when trimming the small surplus. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  (X : Config M B n d L h k m) (Y : Template X)

def rate (i : ι) : ℝ :=
  ((n:ℝ)/L * (1 + 1/(k:ℝ)^3)) / (X.eligible i).ncard

lemma rate_nonneg (i : ι) : 0 ≤ rate X i := by unfold rate; positivity

lemma elig_many {i : ι} {r : Fin L} (hi : i ∈ X.A r) :
    n ≤ 10^122 * (X.eligible i).ncard := by
  rw [← X.pools r i hi]
  exact X.flats.eligible r i hi

lemma elig_pos {i : ι} {r : Fin L} (hi : i ∈ X.A r) :
    0 < ((X.eligible i).ncard:ℝ) := by
  have h := elig_many X hi
  have hp := X.par.npos
  exact_mod_cast (show 0 < (X.eligible i).ncard by omega)

lemma rate_le (i : ι) : rate X i ≤ 1/2 := by
  by_cases he : (X.eligible i).ncard = 0
  · simp [rate,he]
  have hp : (X.eligible i).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ he (by rw [h, ncard_empty])
  obtain ⟨p,hp⟩ := hp
  obtain ⟨r,hi,_⟩ := (X.eligible_info hp).2.2
  have hn : (n:ℝ) ≤ 10^122*(X.eligible i).ncard := by exact_mod_cast elig_many X hi
  have hL : (4:ℝ)*10^122 ≤ L := by linarith only [X.par.Lcast]
  have hb : (n:ℝ)/L ≤ (X.eligible i).ncard/4 := by
    rw [div_le_div_iff₀ X.par.rLp (by norm_num)]
    linarith only [hn,mul_le_mul_of_nonneg_right hL (elig_pos X hi).le]
  have hk : (1:ℝ) + 1/(k:ℝ)^3 ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ X.par.rk1 (n:=3))
    linarith only [h]
  unfold rate
  rw [div_le_iff₀ (elig_pos X hi)]
  exact (mul_le_mul hb hk (by positivity) (by positivity)).trans (by linarith)

lemma rate_lower {i : ι} {r : Fin L} (hi : i ∈ X.A r) :
    (1:ℝ)/L ≤ rate X i := by
  unfold rate
  rw [le_div_iff₀ (elig_pos X hi)]
  calc
    _ ≤ 1/(L:ℝ)*n := mul_le_mul_of_nonneg_left
      (by exact_mod_cast X.elig_le i) (by positivity)
    _ = (n:ℝ)/L := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by
      exact le_add_of_nonneg_right (by positivity))

lemma rate_center {i : ι} {r : Fin L} (hi : i ∈ X.A r) :
    rate X i * ((X.eligible i).ncard/(2*(h:ℝ))) = (n:ℝ)/k + (n:ℝ)/k^4 := by
  have he := elig_pos X hi
  have hL := X.par.rLp
  have hk := X.par.rkp
  have hh := X.par.rhp
  unfold rate
  field_simp
  rw [← X.par.rblocks]
  ring

lemma slot_pos (p : β) : 0 < ((Y.S p).ncard:ℝ) := by
  have h₁ := Y.many p
  have h₂ := X.par.hpos
  have h₃ : 0 < (Y.S p).ncard := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero] at h₁
    omega
  exact_mod_cast h₃

def slotMass (i : ι) (p : β) (z : Slot h) : ℝ :=
  rate X i * (bit (z ∈ Y.S p) / (Y.S p).ncard)

lemma slotMass_nonneg (i : ι) (p : β) (z : Slot h) : 0 ≤ slotMass X Y i p z :=
  mul_nonneg (rate_nonneg X i) (div_nonneg (bit_nonneg _) (by positivity))

lemma sum_slotMass (i : ι) (p : β) : ∑ z, slotMass X Y i p z = rate X i := by
  simp only [slotMass, ← Finset.mul_sum, ← Finset.sum_div, sum_bit_set,
    div_self (slot_pos X Y p).ne', mul_one]

lemma flagged_lower {i : ι} {r : Fin L} (hi : i ∈ X.A r) {p : β} {z : Slot h}
    (hz : z ∈ Y.S p) : 1/(2*(k:ℝ)) ≤ slotMass X Y i p z / 2 := by
  have hc : ((Y.S p).ncard:ℝ) ≤ 2*h := by
    exact_mod_cast (ncard_bound (Y.S p)).trans_eq (card_slot h)
  unfold slotMass
  rw [bit_of_true hz]
  calc
    _ = 1/(L:ℝ) * (1/(2*(h:ℝ))) / 2 := by rw [← X.par.rblocks]; ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (mul_le_mul (rate_lower X hi)
        (one_div_le_one_div_of_le (slot_pos X Y p) hc) (by positivity) (rate_nonneg X i))
        (by norm_num)

abbrev Roll (h : ℕ) := Option (Slot h × Bool)
abbrev Outcome (ι β : Type*) (h : ℕ) := ι × β → Roll h

def mass (x : ι × β) : Roll h → ℝ
  | none => 1 - rate X x.1
  | some (z,_) => slotMass X Y x.1 x.2 z / 2

def draw (x : ι × β) : Law (Roll h) where
  mass := mass X Y x
  nonneg a := by
    rcases a with _|⟨z,b⟩
    · simp only [mass]
      linarith only [rate_le X x.1]
    · exact div_nonneg (slotMass_nonneg X Y x.1 x.2 z) (by norm_num)
  total := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, mass, add_halves, sum_slotMass]
    ring

def offers (z : Slot h) (x : Roll h) : Prop :=
  x = some (z,true) ∨ x = some (z,false)

lemma offer_unique {z t : Slot h} {x : Roll h} (hz : offers z x) (ht : offers t x) :
    z = t := by
  rcases hz with rfl|rfl <;> simp [offers] at ht <;> exact ht

lemma offer_allowed (x : ι × β) {z : Slot h} {a : Roll h}
    (ha : 0 < (draw X Y x).mass a) (hz : offers z a) : z ∈ Y.S x.2 := by
  by_contra h
  rcases hz with rfl|rfl <;> simp [draw,mass,slotMass,h] at ha

lemma prob_eq {Ω : Type*} [Fintype Ω] (μ : Law Ω) (a : Ω) :
    μ.prob (fun x ↦ x = a) = μ.mass a := by
  simp [Law.prob, Law.avg, bit]

lemma prob_offers (x : ι × β) (z : Slot h) :
    (draw X Y x).prob (offers z) = slotMass X Y x.1 x.2 z := by
  have he (a : Roll h) : bit (offers z a) = bit (a = some (z,true)) + bit (a = some (z,false)) := by
    by_cases h : a = some (z,true)
    · subst a
      simp [offers]
    · simp [offers,h]
  simp only [Law.prob, he, Law.avg_add]
  change (draw X Y x).prob (fun a ↦ a = some (z,true)) +
    (draw X Y x).prob (fun a ↦ a = some (z,false)) = _
  rw [prob_eq, prob_eq]
  exact add_halves _

lemma prob_none (x : ι × β) :
    (draw X Y x).prob (fun a ↦ a = none) = 1 - rate X x.1 :=
  prob_eq _ _

lemma prob_used (x : ι × β) :
    (draw X Y x).prob (fun a ↦ a ≠ none) = rate X x.1 := by
  rw [Tree.prob_compl _ (fun a ↦ a = none), prob_none]
  ring

def raw (g : Outcome ι β h) (i : ι) (z : Slot h) : Set β :=
  {p ∈ X.eligible i | offers z (g (i,p))}

def flag (g : Outcome ι β h) (i : ι) (z : Slot h) : Set β :=
  {p ∈ X.eligible i | g (i,p) = some (z,true)}

def chosen (g : Outcome ι β h) (i : ι) : Set β :=
  {p ∈ X.eligible i | g (i,p) ≠ none}

lemma flag_sub (g : Outcome ι β h) (i : ι) (z : Slot h) : flag X g i z ⊆ raw X g i z :=
  fun _ hp ↦ ⟨hp.1,Or.inl hp.2⟩

lemma raw_sub (g : Outcome ι β h) (i : ι) (z : Slot h) : raw X g i z ⊆ chosen X g i := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with h|h <;> rw [h] <;> simp

end Rota.Full.Pick
