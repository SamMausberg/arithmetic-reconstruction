import Arithmetic.Rank.Machines.RankUniversalPacking
import Arithmetic.Rank.Machines.RankUniversalBounds
import Arithmetic.Rank.Machines.RankClockLower

/-!
Uniform lower bound for the normalized rank objective. All estimates are
valid in arbitrary characteristic, even for noninvertible substitutions.
-/
namespace RankUniversal.System
open Module LinearMap
open RankClock (dim_restrict mem_fixed pack pack_with_subspace dim_product)
noncomputable section

variable {ι K W : Type*} {p : Machine ι} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] (s : System p K W)

def loss := finrank K W - finrank K s.G

def h (j : ℕ) := finrank K (s.level j)
def d (j : ℕ) := s.h j - finrank K (s.good j)
def t (j : ℕ) := finrank K (s.positive j)
def v (j : ℕ) := finrank K (s.reader j)

def rawCost := finrank K W - s.v 0 + 24*s.loss
def score : ℝ := (s.rawCost:ℝ) / (finrank K W : ℝ)

theorem clean_bound (j : ℕ) : s.h j ≤ finrank K (s.clean j) + budget j*s.loss :=
  (dim_restrict (s.level j) (orbit s.G s.Z (budget j))).trans
    (Nat.add_le_add_left (orbit_loss s.G s.Z (budget j)) _)

theorem h_initial : 2*s.h 0 ≤ finrank K W + 2*s.loss := by
  have hp := pack (s.clean 0) ⊤ s.S s.S'
    (fun x hx y hy => by
      rw [s.start x (s.clean_le _ hx) y (s.clean_le _ hy),s.initial hx,s.initial hy])
    (by simp)
  rw [finrank_top] at hp
  have hi := s.clean_bound 0
  norm_num [budget] at hi
  omega

theorem d_initial : s.d 0 ≤ s.loss := by
  have hi := Submodule.finrank_mono s.initial_good
  have hr := s.clean_bound 0
  norm_num [budget] at hr
  unfold d
  omega

theorem t_bound (j : ℕ) : s.t j ≤ s.h j :=
  Submodule.finrank_mono (fun _ h => h.1.1)

theorem v_bound (j : ℕ) : s.v j ≤ finrank K W := Submodule.finrank_le _

theorem v_step (j : ℕ) : 2*s.v j ≤ s.t j + s.v (j+1) + 2*budget j*s.loss := by
  have hp := pack (s.reader j ⊓ orbit s.G s.Z (budget j))
    ((s.positive j).prod (s.reader (j+1))) s.R s.M
    (fun x hx y hy => by
      rw [s.readUndo x (origin hx.2 (budget_pos j)) y (origin hy.2 (budget_pos j)),
        mem_fixed.mp hx.1.1.1,mem_fixed.mp hy.1.1.1])
    (fun _ hx _ hy => s.read_into hx hy)
  rw [dim_product] at hp
  have hr := dim_restrict (s.reader j) (orbit s.G s.Z (budget j))
  have hl := orbit_loss s.G s.Z (budget j)
  unfold v t loss
  rw [Nat.mul_assoc]
  omega

theorem h_d_step (j : ℕ) :
    2*s.h (j+1) ≤ s.h j + 2*budget (j+1)*s.loss ∧
    2*s.d (j+1) ≤ s.d j + 2*budget (j+1)*s.loss := by
  obtain ⟨ha,hb⟩ := pack_with_subspace (s.clean (j+1)) (s.good (j+1))
    (s.level j) (s.good j) (s.good_le j) s.U s.J
    (fun _ hx _ hy => s.back hx hy) (fun _ hx _ hy => s.into hx hy)
    (fun _ hx _ hy h => s.transfer_good hx hy h)
  have hr := s.clean_bound (j+1)
  unfold d h
  unfold h at hr
  rw [Nat.mul_assoc]
  omega

theorem t_zero (j : ℕ) (he : p.emit j = 0) : s.t j ≤ s.d j := by
  have hbot : s.positive j ⊓ s.good j = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have h₁ := s.test_on_good hx.2 p.first
    have h₂ := s.test_on_good hx.2 p.second
    rw [mem_fixed.mp hx.1.1.2] at h₁
    rw [mem_fixed.mp hx.1.2] at h₂
    by_cases h : p.run j p.first = 0
    · have h' : p.run j p.second ≠ 0 := by
        intro h'
        have := (p.emit_one j).mpr ⟨h,h'⟩
        omega
      rw [if_neg h'] at h₂
      exact h₂
    · rw [if_neg h] at h₁
      exact h₁
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (s.positive j) (s.good j)
  rw [hbot,finrank_bot] at hsum
  have hi := Submodule.finrank_mono
    (show s.positive j ⊔ s.good j ≤ s.level j from
      sup_le (fun _ h => h.1.1) (s.good_le j))
  unfold t d h
  omega

theorem reader_bound (γ : ℝ) (hγ : ∀ k, p.reward k ≤ γ) :
    (s.v 0:ℝ) ≤ finrank K W * γ + 24*s.loss :=
  rank_bound p γ hγ (finrank K W) s.loss s.h s.d s.t s.v s.h_initial s.d_initial
    (fun j => (s.h_d_step j).1) (fun j => (s.h_d_step j).2)
    s.t_bound s.t_zero s.v_step s.v_bound

theorem lower_bound (hn : 0 < finrank K W) (γ : ℝ) (hγ : ∀ k, p.reward k ≤ γ) :
    1-γ ≤ s.score := by
  unfold score rawCost
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),Nat.cast_add,Nat.cast_sub (s.v_bound 0),
    Nat.cast_mul,Nat.cast_ofNat]
  linarith only [s.reader_bound γ hγ]

end
end RankUniversal.System
