import Arithmetic.Rank.Machines.RankTapeSystem
import Arithmetic.Rank.Machines.RankTapeBounds

/-!
Each backward chain adds only the codimensions already charged to the
clock relations. Summability gives one fixed coefficient for all writers.
-/
namespace RankUniversal.Tape.Core
open Module LinearMap
open RankClock (dim_restrict mem_fixed pack dim_product)
noncomputable section

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {p : Writer ι}
    {s : Calendar.System p.schedule K W} (c : Core s)

def loss := s.loss + (finrank K W - finrank K c.E)
def cost := finrank K W - s.v 0 + 64*c.loss
def score : ℝ := (c.cost:ℝ) / (finrank K W:ℝ)

def signal (j : ℕ) := s.level j ⊓ Calendar.agree (c.u.bit*c.u.out) c.u.out
def t (j : ℕ) := finrank K (c.signal j)

theorem chunk_loss (j : ℕ) :
    finrank K W - finrank K (c.chunk j) ≤ budget j*c.loss := by
  have h := dim_restrict (orbit s.G s.Z (budget j)) c.E
  have ho := orbit_loss s.G s.Z (budget j)
  have he := Nat.le_mul_of_pos_left (finrank K W - finrank K c.E) (budget_pos j)
  unfold chunk loss Calendar.System.loss
  rw [Nat.mul_add]
  omega

theorem memory_loss (j : ℕ) :
    finrank K W - finrank K (c.memory j) ≤ (j+1)^3*c.loss := by
  induction j with
  | zero => exact c.chunk_loss 0
  | succ j ih =>
    have hr := dim_restrict (c.chunk (j+1)) ((c.memory j).comap (left s))
    have hc := comap_loss (c.memory j) (left s)
    have hs := c.chunk_loss (j+1)
    have hm : budget (j+1)+(j+1)^3 ≤ (j+1+1)^3 := by
      unfold budget
      rw [pow_succ _ 2]
      nlinarith [Nat.zero_le (j^2)]
    have hh := Nat.mul_le_mul_right c.loss hm
    rw [Nat.add_mul] at hh
    rw [memory]
    omega

theorem t_bound (j : ℕ) : c.t j ≤ s.h j := Submodule.finrank_mono inf_le_left

theorem t_zero (m : ℕ) [CharP K m] (j : ℕ) (he : p.digitAt m j = 0) :
    c.t j ≤ (j+1)^3*c.loss := by
  have hn : ¬ p.emits m j := by
    intro h
    simp [Writer.digitAt,h] at he
  have hb : c.signal j ⊓ c.memory j = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    exact c.u.correct_zero p (c.correct m hx.1.1 hx.2).2 hn (Calendar.mem_agree.mp hx.1.2)
  have hr := dim_restrict (c.signal j) (c.memory j)
  rw [hb,finrank_bot,zero_add] at hr
  exact hr.trans (c.memory_loss _)

theorem v_step (h : c.Reads) (j : ℕ) :
    2*s.v j ≤ c.t j + s.v (j+1) + 2*budget j*c.loss := by
  have hp := pack (s.reader j ⊓ c.chunk j)
    ((c.signal j).prod (s.reader (j+1))) s.R s.M
    (fun x hx y hy => by
      rw [s.readUndo x (origin hx.2.1 (budget_pos j)) y (origin hy.2.1 (budget_pos j)),
        mem_fixed.mp hx.1.1.1,mem_fixed.mp hy.1.1.1])
    (fun x hx y hy => by
      have hi := s.read_into (j:=j) (x:=x) (y:=y) ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩
      exact ⟨⟨hi.1.1.1,Calendar.mem_agree.mpr (h x hx.2.2 y hy.2.2)⟩,hi.2⟩)
  rw [dim_product] at hp
  have hr := dim_restrict (s.reader j) (c.chunk j)
  have hl := c.chunk_loss j
  unfold Calendar.System.v t
  rw [Nat.mul_assoc]
  omega

theorem reader_bound (m : ℕ) [CharP K m] (h : c.Reads) (γ : ℝ)
    (hγ : ∀ k, p.reward m k ≤ γ) :
    (s.v 0:ℝ) ≤ finrank K W * γ + 64*c.loss := by
  have hl : s.loss ≤ c.loss := Nat.le_add_right _ _
  exact rank_bound p m γ hγ (finrank K W) c.loss s.h c.t s.v
    (s.h_initial.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _))
    (fun j => (s.h_d_step (p.projects m) j).1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _))
    c.t_bound (c.t_zero m) (c.v_step h) s.v_bound

theorem lower (m : ℕ) [CharP K m] (h : c.Reads) (hn : 0 < finrank K W) (γ : ℝ)
    (hγ : ∀ k, p.reward m k ≤ γ) :
    1-γ ≤ c.score := by
  unfold score cost
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),Nat.cast_add,Nat.cast_sub (s.v_bound 0),
    Nat.cast_mul,Nat.cast_ofNat]
  linarith only [c.reader_bound m h γ hγ]

end
end RankUniversal.Tape.Core
