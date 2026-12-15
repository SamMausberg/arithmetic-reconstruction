import Arithmetic.Rank.Rational.KneserRecover

/-!
# Simultaneous recovery at controlled rank cost

All parameters in the estimate are finite and explicit.
-/
namespace RankGap.Kneser.Lift
open Finset Module Transfer Graph922
noncomputable section
open scoped Classical

abbrev Test (α : Type*) (f : ℕ) :=
  Finset (Token α f) × Finset (Token α f) × Finset (Token α f) × Bool

def budget (α : Type*) [Fintype α] (f m : ℕ) :=
  Fintype.card (Test α f)*((m+m)*m)

variable {K W α : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype α] [DecidableEq α] {m f n c : ℕ} {G : SimpleGraph α}
    {P : Finset (Token α f) → End K W} {X : End K W}

def applies (G : SimpleGraph α) (f m : ℕ) (A B C : Finset (Token α f)) :=
  ∃ i j, valid G i j ∧ Good (bag f i j) m A ∧ Good (bag f i j) m B ∧
    Good (bag f i j) m C ∧ Disjoint A B ∧ C ⊆ A ∪ B

def damage (G : SimpleGraph α) (m : ℕ) (P : Finset (Token α f) → End K W)
    (t : Test α f) : End K W :=
  let A := t.1
  let B := t.2.1
  let C := t.2.2.1
  if applies G f m A B C then
    if t.2.2.2 then (P A+P B)*P C-P C else P C*(P A+P B)-P C
  else 0

theorem common (hm : 0 < m) (ht : 2*m < f+3)
    (F : ∀ i j, valid G i j → Family (bag f i j) m (m*n) P) :
    ∃ X : End K W, Near X 1 (budget α f m * (finrank K W - (f+3)*n)) ∧
      ∀ i j, valid G i j → Slice (bag f i j) m (m*n) P X := by
  let b := (m+m)*(m*(finrank K W-(f+3)*n))
  have hb (t : Test α f) (_ : t ∈ univ) : rk (damage G m P t) ≤ b := by
    obtain ⟨A,B,C,d⟩ := t
    simp only [damage]
    by_cases h : applies G f m A B C
    · rw [if_pos h]
      obtain ⟨i,j,hij,ha,hb,hc,hd,hs⟩ := h
      have h₀ : 2*m < (bag f i j).card := by rwa [bag_card]
      have he : b = (m+m)*(m*finrank K W - (bag f i j).card*(m*n)) := by
        rw [bag_card,mul_left_comm (f+3) m,← Nat.mul_sub]
      rw [he]
      cases d
      · exact (F _ _ hij).dual_deficit hm h₀ ha hb hc hd hs
      exact ((F _ _ hij).deficit hm h₀ ha hb hc hd hs).2
    rw [if_neg h,rk_zero]
    exact Nat.zero_le _
  obtain ⟨X,hx,hz⟩ := cut_common univ (damage G m P) hb
  rw [card_univ] at hx
  refine ⟨X,by simpa only [budget,b,mul_assoc] using hx,?_⟩
  intro i j hij
  have hv : 2*m < (bag f i j).card := by rwa [bag_card]
  refine ⟨F i j hij,hm,⟨hv,?_,?_⟩⟩
  · intro A B C ha hb hc hd hs
    have h : applies G f m A B C := ⟨_,_,hij,ha,hb,hc,hd,hs⟩
    have hu := hz (A,B,C,false) (mem_univ _)
    simp only [damage,if_pos h,Bool.false_eq_true,if_false,sub_mul,sub_eq_zero,mul_add,add_mul] at hu
    exact hu
  intro A B C ha hb hc hd hs
  have h : applies G f m A B C := ⟨_,_,hij,ha,hb,hc,hd,hs⟩
  have hu := hz (A,B,C,true) (mem_univ _)
  simp only [damage,if_pos h,if_true,sub_mul,sub_eq_zero,add_mul] at hu
  exact hu

variable [Nonempty α] {r : ℕ}

theorem large_part (hm : 0 < m) (ht : 2*m < f+3)
    (h : r ∈ rankSet K (graph G f m) (m*n)) :
    let d := n - 2*(budget α f m * (r-(f+3)*n))
    ∃ a ∈ rankSet K G d, a+f*d ≤ r := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨X,hx,hX⟩ := common (G:=G) (P:=read (factor A ha)) (n:=n) hm ht
    (fun _ _ hij => at_bag _ (factor_matches A ha) hm hij)
  have h := recover hX hx
  rwa [factor_size] at h

end
end RankGap.Kneser.Lift
