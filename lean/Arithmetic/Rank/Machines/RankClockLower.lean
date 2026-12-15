import Arithmetic.Rank.Machines.RankClockSystem

/-!
A characteristic-zero lower bound for every substitution. The common
defect subspace accounts at once for every failed block equation.
-/
namespace RankClock
open Module LinearMap
noncomputable section

variable {K W Y : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Y]
  [Module K Y] [FiniteDimensional K W] [FiniteDimensional K Y]

theorem pack (S : Submodule K W) (H : Submodule K Y)
    (U : W × W →ₗ[K] Y) (J : Y →ₗ[K] W × W)
    (undo : ∀ x ∈ S, ∀ y ∈ S, J (U (x,y)) = (x,y))
    (into : ∀ x ∈ S, ∀ y ∈ S, U (x,y) ∈ H) :
    2*finrank K S ≤ finrank K H :=
  (pack_with_subspace S ⊤ H ⊥ bot_le U J undo into (by simp)).1

namespace System
variable (s : System K W)

def loss := finrank K W - finrank K s.G

def h (j : ℕ) := finrank K (s.V j)
def d (j : ℕ) := s.h j - finrank K (s.good j)
def t (j : ℕ) := finrank K (s.pos j)
def v (j : ℕ) := finrank K (s.reader j)

/-- The codimension of the reader's initial level plus four copies of
the common error codimension. -/
def rawCost := finrank K W - s.v 0 + 4*s.loss
def score : ℝ := (s.rawCost:ℝ) / (finrank K W : ℝ)

theorem h_initial : 2*s.h 0 ≤ finrank K W + 2*s.loss := by
  have hp := pack (s.V 0 ⊓ s.G) ⊤ s.S s.S'
    (fun x hx y hy => by rw [s.start x hx.2 y hy.2,s.initial hx,s.initial hy])
    (by simp)
  rw [finrank_top] at hp
  have hr := dim_restrict (s.V 0) s.G
  unfold h loss
  omega

theorem d_initial : s.d 0 ≤ s.loss := by
  have hi := Submodule.finrank_mono s.initial_good
  have hr := dim_restrict (s.V 0) s.G
  unfold d h loss
  omega

theorem t_bound (j : ℕ) : s.t j ≤ s.h j := Submodule.finrank_mono inf_le_left

theorem v_bound (j : ℕ) : s.v j ≤ finrank K W := Submodule.finrank_le _

theorem v_step (j : ℕ) : 2*s.v j ≤ s.t j + s.v (j+1) + 2*s.loss := by
  have hp := pack (s.reader j ⊓ s.G) ((s.pos j).prod (s.reader (j+1))) s.R s.M
    (fun x hx y hy => by rw [s.readUndo x hx.2 y hy.2,mem_fixed.mp hx.1.1,
      mem_fixed.mp hy.1.1])
    (fun _ hx _ hy => s.read_into hx hy)
  rw [dim_product] at hp
  have hr := dim_restrict (s.reader j) s.G
  unfold v t loss
  omega

variable [CharZero K]

theorem h_d_step (j : ℕ) :
    2*s.h (j+1) ≤ s.h j + 2*s.loss ∧ 2*s.d (j+1) ≤ s.d j + 2*s.loss := by
  obtain ⟨ha,hb⟩ := pack_with_subspace (s.V (j+1) ⊓ s.G) (s.good (j+1))
    (s.V j) (s.good j) (s.good_le j) s.U s.J
    (fun _ hx _ hy => s.back hx hy) (fun _ hx _ hy => s.into hx hy)
    (fun _ hx _ hy h => s.transfer_good hx hy h)
  have hr := dim_restrict (s.V (j+1)) s.G
  unfold d h loss
  omega

theorem t_zero (j : ℕ) (he : emit j = 0) : s.t j ≤ s.d j := by
  have hbot : s.pos j ⊓ s.good j = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hq := s.test_on_good hx.2
    rw [he,Nat.cast_zero,zero_smul,mem_fixed.mp hx.1.2] at hq
    exact hq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (s.pos j) (s.good j)
  rw [hbot, finrank_bot] at hsum
  have hi := Submodule.finrank_mono
    (show s.pos j ⊔ s.good j ≤ s.V j from sup_le inf_le_left (s.good_le j))
  unfold t d h
  omega

theorem reader_bound :
    (s.v 0:ℝ) ≤ finrank K W * γ + 4*s.loss := by
  have h₀ := s.h_initial
  have d₀ := s.d_initial
  have hn := s.v_bound
  -- The numerical inequality is used with one fewer unit of initial loss
  -- by the following exact adjusted input.
  have hmain := rank_bound (finrank K W) s.loss (s.v 0+s.loss)
    s.h s.d s.t s.v h₀ d₀ (fun j => (s.h_d_step j).1)
    (fun j => (s.h_d_step j).2) s.t_bound s.t_zero s.v_step hn le_rfl
  rw [Nat.cast_add] at hmain
  linarith only [hmain]

theorem lower_bound (hn : 0 < finrank K W) : 1 - γ ≤ s.score := by
  unfold score rawCost
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),Nat.cast_add,Nat.cast_sub (s.v_bound 0),
    Nat.cast_mul,Nat.cast_ofNat]
  linarith only [s.reader_bound]

theorem strict_bound (hn : 0 < finrank K W) : 1 - γ < s.score := by
  apply lt_of_le_of_ne (s.lower_bound hn)
  intro h
  apply reward_transcendental
  rw [h,score,div_eq_mul_inv]
  exact (isAlgebraic_nat _).mul (isAlgebraic_nat _).inv

end System
end
end RankClock
