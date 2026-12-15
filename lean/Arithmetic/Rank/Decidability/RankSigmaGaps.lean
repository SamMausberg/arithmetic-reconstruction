import Arithmetic.Rank.Machines.RankUniversalTranscendence

/-!
A program with arbitrarily large relative gaps in its output either
becomes silent and attains its minimum, or has a Liouville reward.
-/
namespace RankUniversal.Machine
open Polynomial
noncomputable section

variable {ι : Type*} (p : Machine ι)

def Quiet : Prop := ∃ k, ∀ j ≥ k, p.emit j = 0

def Sparse : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ j, k ≤ j → j < k*n → p.emit j = 0

def value : ℝ := sSup (Set.range p.reward)

def tail (k : ℕ) : ℝ := 1/(3*4^k)

theorem tail_pos (k : ℕ) : 0 < tail k := by unfold tail; positivity

theorem tail_step (k : ℕ) : tail k = 1/4^(k+1) + tail (k+1) := by
  unfold tail
  rw [pow_succ]
  field_simp
  ring

theorem upper_mono : Antitone (fun k => p.reward k + tail k) := by
  apply antitone_nat_of_succ_le
  intro k
  dsimp only
  have he := div_le_div_of_nonneg_right (show (p.emit k:ℝ) ≤ 1 by exact_mod_cast p.emit_le k)
    (by positivity : (0:ℝ) ≤ 4^(k+1))
  rw [p.reward_step]
  linarith only [he,tail_step k]

theorem upper_bound (k : ℕ) : p.reward k + tail k ∈ upperBounds (Set.range p.reward) := by
  rintro _ ⟨j,rfl⟩
  rcases Nat.le_total j k with h|h
  · exact (p.reward_mono h).trans (le_add_of_nonneg_right (tail_pos _).le)
  · exact (le_add_of_nonneg_right (tail_pos _).le).trans (p.upper_mono h)

theorem value_lub : IsLUB (Set.range p.reward) p.value :=
  isLUB_csSup (Set.range_nonempty _) ⟨_,p.upper_bound 0⟩

theorem glb (K : Type*) [Field K] : IsGLB (NCPoly.costs K (objective p)) (1-p.value) :=
  (profile p K p.value).mpr p.value_lub

theorem error_bound (k : ℕ) :
    p.reward k ≤ p.value ∧ p.value ≤ p.reward k + 1/(3*4^k) :=
  ⟨p.value_lub.1 (Set.mem_range_self _),p.value_lub.2 (p.upper_bound k)⟩

theorem strict_reward (h : ¬p.Quiet) (k : ℕ) : p.reward k < p.value := by
  unfold Quiet at h
  push_neg at h
  obtain ⟨j,hj,he⟩ := h k
  have hpos : 0 < p.emit j := Nat.pos_of_ne_zero he
  have hp : p.reward j < p.reward (j+1) := by
    rw [p.reward_step]
    exact lt_add_of_pos_right _ (by positivity)
  exact ((p.reward_mono hj).trans_lt hp).trans_le (p.error_bound _).1

theorem reward_ratio (k : ℕ) : ∃ a : ℕ, p.reward k = (a:ℝ)/4^k := by
  induction k with
  | zero => exact ⟨0,by simp [reward_zero]⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨4*a+p.emit k,?_⟩
    rw [p.reward_step,ha,pow_succ]
    push_cast
    field_simp

theorem no_emission {k d : ℕ} (h : ∀ j, k ≤ j → j < d → p.emit j = 0) :
    p.reward d ≤ p.reward k := by
  rcases Nat.le_total d k with hd|hd
  · exact p.reward_mono hd
  · induction d, hd using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hi := ih (fun i h₁ h₂ => h i h₁ (by omega))
      rw [p.reward_step,h j hj (by omega),Nat.cast_zero,zero_div,add_zero]
      exact hi

theorem value_liouville (hs : p.Sparse) (hq : ¬p.Quiet) : Liouville p.value := by
  intro n
  obtain ⟨k,hk,hgap⟩ := hs n
  obtain ⟨a,ha⟩ := p.reward_ratio k
  refine ⟨a,(4:ℤ)^k,one_lt_pow₀ (by norm_num) hk.ne',?_⟩
  push_cast
  rw [← ha]
  have hpos := p.strict_reward hq k
  refine ⟨hpos.ne',?_⟩
  rw [abs_of_pos (sub_pos.mpr hpos),←pow_mul]
  have hu := (p.error_bound (k*n)).2
  have hr := p.no_emission hgap
  have ht : 1/(3*4^(k*n)) < 1/(4:ℝ)^(k*n) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith only [show (0:ℝ) < 4^(k*n) by positivity]
  linarith only [hu,hr,ht]

theorem complement_transcendental (hs : p.Sparse) (hq : ¬p.Quiet) :
    Transcendental ℤ (1-p.value) := by
  intro h
  have hi : IsAlgebraic ℤ (1:ℝ) := isAlgebraic_one
  apply (p.value_liouville hs hq).transcendental
  convert hi.sub h using 1
  ring

theorem attainment_iff (K : Type*) [Field K] (hs : p.Sparse) :
    (∃ w, IsLeast (NCPoly.costs K (objective p)) w) ↔ p.Quiet := by
  constructor
  · rintro ⟨w,hw⟩
    by_contra hq
    have he := (p.glb K).unique hw.isGLB
    have ha := cost_algebraic _ hw.1
    rw [← he] at ha
    exact p.complement_transcendental hs hq ha
  · rintro ⟨k,h⟩
    exact ⟨_,attained_if_stops p K k h⟩

end
end RankUniversal.Machine
