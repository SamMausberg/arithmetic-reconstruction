import Arithmetic.Rank.Rational.KneserCuts
import Arithmetic.Rank.Rational.KneserTransfer

/-!
# Stability of the denominator change at every block size

The excess above the slope is preserved up to a fixed multiplicative
factor. In particular, a zero limiting excess is preserved both ways.
-/
namespace RankGap.Kneser.Lift
open Module Transfer Graph922 Profiles
noncomputable section

def loss (α : Type*) [Fintype α] (f m : ℕ) :=
  1+(f+Fintype.card α)*(2*budget α f m)

variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {m f n r : ℕ}

theorem base (hm : 0 < m) (ht : 2*m < f+3)
    (h : r ∈ rankSet K (graph G f m) (m*n)) : (f+3)*n ≤ r := by
  have h' := lower hm ht h
  rw [mul_left_comm] at h'
  exact Nat.le_of_mul_le_mul_left h' hm

theorem stability (hm : 0 < m) (ht : 2*m < f+3)
    (h : r ∈ rankSet K (graph G f m) (m*n)) :
    ∃ a ∈ rankSet K G n, a ≤ 3*n + loss α f m*(r-(f+3)*n) := by
  let e := r-(f+3)*n
  let d := n-2*(budget α f m*e)
  obtain ⟨a,ha,hu⟩ := large_part hm ht h
  obtain ⟨b,hb,hb'⟩ := rank_nonempty K G (n-d)
  obtain ⟨x,hx,hx'⟩ := rank_add_le ha hb
  have hd : d ≤ n := Nat.sub_le _ _
  rw [Nat.add_sub_of_le hd] at hx
  refine ⟨x,hx,?_⟩
  have h₁ : n-d ≤ (2*budget α f m)*e := by unfold d; rw [mul_assoc]; omega
  have h₂ := Nat.mul_le_mul_left (f+Fintype.card α) h₁
  have h₃ : r = (f+3)*n + e := (Nat.add_sub_of_le (base hm ht h)).symm
  have h₄ : f*n = f*d+f*(n-d) := by rw [←mul_add,Nat.add_sub_of_le hd]
  change a+f*d ≤ r at hu
  change x ≤ 3*n+loss α f m*e
  unfold loss
  rw [add_mul,one_mul,mul_assoc]
  rw [add_mul (f) (Fintype.card α)] at h₂
  rw [add_mul] at h₃
  omega

theorem bounds (hm : 0 < m) (ht : 2*m < f+3) (h : 3*n ≤ least K G n) :
    let a := least K G n - 3*n
    let b := least K (graph G f m) (m*n) - (f+3)*n
    b ≤ a ∧ a ≤ loss α f m * b := by
  obtain ⟨r,hr,hr'⟩ := upper m f (minimum K G n).1 h
  have hi := (minimum K (graph G f m) (m*n)).2 hr
  obtain ⟨x,hx,hx'⟩ := stability hm ht (minimum K (graph G f m) (m*n)).1
  have hl := (minimum K G n).2 hx
  dsimp
  rw [add_mul] at hx' ⊢
  omega

end
end RankGap.Kneser.Lift

namespace RankGap.Profiles
open Graph922
variable {K α : Type*} [Field K] [Fintype α] {G : SimpleGraph α}
    {m n r : ℕ}

theorem replicate (m : ℕ) (h : r ∈ rankSet K G n) :
    ∃ a ∈ rankSet K G (m*n), a ≤ m*r := by
  induction m with
  | zero =>
    rw [zero_mul,zero_mul]
    exact ⟨_,(minimum K G 0).1,(subadd K G).1.le⟩
  | succ m ih =>
    obtain ⟨a,ha,hu⟩ := ih
    obtain ⟨b,hb,hb'⟩ := rank_add_le ha h
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ⟨b,hb,hb'.trans (Nat.add_le_add_right hu _)⟩

end RankGap.Profiles
