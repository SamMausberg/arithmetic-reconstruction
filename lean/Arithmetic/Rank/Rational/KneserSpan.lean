import Arithmetic.Rank.Rational.KneserEntropy
import Arithmetic.Rank.Rational.KneserWalk
import Arithmetic.Rank.Profiles.RootReflection

/-! Sums of consecutive spaces and unions of the associated label sets. -/
namespace RankGap.Kneser
open Finset Module Transfer
noncomputable section

section Join
variable {L : Type*} [SemilatticeSup L]

def strip (f : ℕ → L) (i : ℕ) : ℕ → L
  | 0 => f i
  | k+1 => f i ⊔ strip f (i+1) k

theorem strip_end (f : ℕ → L) (i j : ℕ) :
    strip f i (j+1) = strip f i j ⊔ f (i+(j+1)) := by
  induction j generalizing i with
  | zero => simp [strip]
  | succ j ih =>
    rw [strip, ih, ← sup_assoc, ← strip, show i+1+(j+1) = i+(j+1+1) by omega]

theorem strip_sub (f : ℕ → L) (i j : ℕ) {k : ℕ} (hk : k ≤ j) :
    f (i+k) ≤ strip f i j := by
  induction j generalizing i k with
  | zero =>
    rw [show k=0 by omega, Nat.add_zero, strip]
  | succ j ih =>
    rw [strip]
    cases k with
    | zero => exact le_sup_left
    | succ k =>
      rw [show i+(k+1)=i+1+k by omega]
      exact (ih (i+1) (by omega)).trans le_sup_right

theorem strip_le (f : ℕ → L) (i j : ℕ) (x : L) (h : ∀ k ≤ j, f (i+k) ≤ x) :
    strip f i j ≤ x := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    rw [strip_end]
    exact sup_le (ih (fun k hk => h k (by omega))) (h _ le_rfl)

theorem strip_period (f : ℕ → L) (j : ℕ) {p : ℕ} (per : ∀ i, f (p+i)=f i) :
    strip f p j = strip f 0 j := by
  induction j with
  | zero => simpa [strip] using per 0
  | succ j ih => rw [strip_end, strip_end,ih,per,Nat.zero_add]

end Join

variable {α K W : Type*} [DecidableEq α] [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {E A B C : Finset α} {m n : ℕ}

theorem card_strip (f : ℕ → Finset α) (hf : ∀ i, (f i).card = m)
    (hc : ∀ i, (f i ∪ f (i+1)).card ≤ m+1) (i j : ℕ) :
    (strip f i j).card ≤ m+j := by
  induction j with
  | zero => simp [strip,hf]
  | succ j ih =>
    rw [strip_end]
    have h : f (i+j) ⊆ strip f i j := strip_sub f i j le_rfl
    have h₁ := card_le_card (inter_subset_inter h (Subset.refl (f (i+j+1))))
    have h₂ := card_union_add_card_inter (f (i+j)) (f (i+j+1))
    have h₃ := card_union_add_card_inter (strip f i j) (f (i+j+1))
    rw [hf,hf] at h₂
    rw [hf] at h₃
    change (strip f i j ∪ f (i+(j+1))).card ≤ _
    rw [← Nat.add_assoc i j 1]
    have h₄ := hc (i+j)
    omega

abbrev dim (S : Submodule K W) := finrank K S

theorem submod (f : ℕ → Submodule K W) (i j : ℕ) :
    dim (strip f i (j+2)) + dim (strip f (i+1) j) ≤
      dim (strip f i (j+1)) + dim (strip f (i+1) (j+1)) := by
  have he : strip f i (j+2) =
      strip f i (j+1) ⊔ strip f (i+1) (j+1) := by
    change f i ⊔ strip f (i+1) (j+1) =
      (f i ⊔ strip f (i+1) j) ⊔ strip f (i+1) (j+1)
    rw [sup_assoc, sup_eq_right.mpr (show strip f (i+1) j ≤
      strip f (i+1) (j+1) by rw [strip_end]; exact le_sup_left)]
  have hi : strip f (i+1) j ≤ strip f i (j+1) ⊓ strip f (i+1) (j+1) :=
    le_inf (by rw [strip]; exact le_sup_right)
      (by rw [strip_end]; exact le_sup_left)
  unfold dim
  rw [he, ← Submodule.finrank_sup_add_finrank_inf_eq (strip f i (j+1)) (strip f (i+1) (j+1))]
  exact Nat.add_le_add_left (Submodule.finrank_mono hi) _

def Family (E : Finset α) (m n : ℕ) (P : Finset α → End K W) : Prop :=
  (∀ A, Good E m A → P A * P A = P A) ∧
  (∀ A, Good E m A → rk (P A) = n) ∧
  (∀ A B, Good E m A → Good E m B → Disjoint A B → P A * P B = 0)

namespace Family
variable {P : Finset α → End K W} (F : Family E m n P)
include F

theorem pack_away (D : Finset α) (hd : D ⊆ E) (k : ℕ) (hk : k*m ≤ D.card) :
    ∃ T : End K W, T*T=T ∧ rk T = k*n ∧
    ∀ A, Good E m A → Disjoint A D → T*P A = 0 ∧ P A*T = 0 := by
  induction k generalizing D with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨A,ha,hc⟩ := le_card_iff_exists_subset_card.mp (show m ≤ D.card by omega)
    have hA : Good E m A := ⟨ha.trans hd,hc⟩
    have hh : k*m ≤ (D \ A).card := by rw [card_sdiff_of_subset ha]; omega
    obtain ⟨T,ht,hr,hz⟩ := ih (D \ A) (sdiff_subset.trans hd) hh
    obtain ⟨h₁,h₂⟩ := hz A hA disjoint_sdiff
    refine ⟨T+P A,?_,?_,?_⟩
    · rw [add_mul,mul_add,mul_add,ht,F.1 A hA,h₁,h₂,add_zero,zero_add]
    · rw [rk_orth_add ht (F.1 A hA) h₁ h₂,hr,F.2.1 A hA,Nat.succ_mul]
    intro B hb hba
    obtain ⟨h₃,h₄⟩ := hz B hb (Disjoint.mono_right sdiff_subset hba)
    have hd' := Disjoint.mono_right ha hba
    rw [add_mul,mul_add,h₃,h₄,F.2.2 _ _ hA hb hd'.symm,F.2.2 _ _ hb hA hd']
    simp

end Family
end
end RankGap.Kneser
