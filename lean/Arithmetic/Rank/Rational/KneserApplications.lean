import Arithmetic.Rank.Rational.KneserTransfer
import Arithmetic.Rank.Ternary.TriProfiles
import Arithmetic.Rank.Profiles.GraphThreshold
import Mathlib.Algebra.Field.ULift

/-!
# Classification at rational values above two

All graphs are chosen before the field. The formula gives the entire
equality spectrum, including when the fraction has not been reduced.
-/
open RankGap RankGap.Graph922 RankGap.Profiles RankGap.Kneser.Lift
open scoped Classical
noncomputable section
universe u

namespace Profile

variable {m t : ℕ}

theorem indicator_rational (hm : 0 < m) (ht : 2*m < t) (S : Set ℕ)
    (h0 : 0 ∈ S) (hadd : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α), ∀ (K : Type u) [Field K],
      fractionalHaemers K G = (t:ℝ)/m ∧
      (∀ d, 0 < d → IsLeast (rankSet K G (m*d)) (t*d+indicator S d)) ∧
      (∀ n, optimal K G n ↔ ∃ d ∈ S, n=m*d) := by
  obtain ⟨α,_,_,G,hG⟩ := indicator_three.{u} S h0 hadd
  refine ⟨_,inferInstance,change G t m,?_⟩
  intro K _
  obtain ⟨hv,hp,he⟩ := change_profile hm ht (c:=indicator S)
    (fun d _ => by simp [indicator]; split <;> decide) (fun d hd => ((hG K).2 d hd).1)
  refine ⟨hv,hp,?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact iff_of_true (optimal_zero K _) ⟨0,h0,(Nat.mul_zero _).symm⟩
  rw [he n hn]
  exact exists_congr fun d => by rw [indicator_zero,and_comm]

theorem classify (hm : 0 < m) (ht : 2*m < t) (cop : Nat.Coprime t m) (A : Set ℕ) :
    (∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α),
        ∀ (K : Type u) [Field K], fractionalHaemers K G = (t:ℝ)/m ∧
          ∀ n, optimal K G n ↔ n ∈ A) ↔
    ∃ S : Set ℕ, 0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧
      (∀ n, n ∈ A ↔ ∃ d ∈ S, n=m*d) := by
  constructor
  · rintro ⟨α,_,G,h⟩
    obtain ⟨hv,he⟩ := h (ULift.{u} ℚ)
    obtain ⟨S,h0,hadd,hS⟩ := reduced hm cop hv
    exact ⟨S,h0,hadd,fun n => (he n).symm.trans (hS n)⟩
  rintro ⟨S,h0,hadd,hS⟩
  obtain ⟨α,_,G,hG⟩ := indicator_rational.{u} hm ht S h0 hadd
  exact ⟨α,inferInstance,G,fun K _ => ⟨(hG K).1,fun n =>
    ((hG K).2.2 n).trans (hS n).symm⟩⟩

theorem missing (hm : 0 < m) (ht : 2*m < t) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α), ∀ (K : Type u) [Field K],
      fractionalHaemers K G = (t:ℝ)/m ∧ fractionalHaemers K G ∉ ratios K G ∧
      ∀ d, 0 < d → IsLeast (rankSet K G (m*d)) (t*d+1) := by
  obtain ⟨α,_,G,h⟩ := indicator_rational.{u} hm ht {0} rfl
    (by intro a ha b hb; simp_all)
  refine ⟨_,inferInstance,G,fun K _ => ⟨(h K).1,?_,?_⟩⟩
  · rw [←optimal_iff_mem]
    rintro ⟨n,hn,he⟩
    obtain ⟨d,hd,rfl⟩ := ((h K).2.2 n).mp he
    simp [show d = 0 from hd] at hn
  intro d hd
  simpa [indicator,hd.ne'] using (h K).2.1 d hd

theorem Family.rational {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (F : Family α β) (hm : 0 < m) (ht : 2*m < t) :
    ∃ (γ : Type) (_ : Fintype γ) (G : SimpleGraph γ), ∀ (K : Type u) [Field K],
      fractionalHaemers K G = (t:ℝ)/m ∧
      (∀ d, 0 < d → IsLeast (rankSet K G (m*d))
        (t*d+indicator {b | F.Covers b} d)) ∧
      (∀ n, 0 < n → (optimal K G n ↔ ∃ d, n=m*d ∧ F.Covers d)) := by
  obtain ⟨γ,_,_,G,hG⟩ := Family.switch.{u} F
  refine ⟨_,inferInstance,change G t m,?_⟩
  intro K _
  obtain ⟨hv,hp,he⟩ := change_profile hm ht (c:=indicator {b|F.Covers b})
    (fun d _ => by simp [indicator]; split <;> decide) (fun d hd => ((hG K).2 d hd).1)
  exact ⟨hv,hp,fun n hn => by simpa only [indicator_zero,Set.mem_setOf_eq] using he n hn⟩

end Profile

namespace RankGap.Ternary.Compile
open NCPoly
variable {Γ σ τ : Type*} [Fintype σ] [Fintype τ] {t m : ℕ}

def rationalGraph (F : Matrix σ τ (Expr Γ)) (t m : ℕ) :=
  change (G F) t m

theorem rational (F : Matrix σ τ (Expr Γ)) (K : Type*) [Field K]
    (hm : 0 < m) (ht : 2*m < t) :
    fractionalHaemers K (rationalGraph F t m) = (t:ℝ)/m ∧
    (∀ d, 0 < d → IsLeast (rankSet K (rationalGraph F t m) (m*d))
      (t*d+(if HasSolution F K d then 0 else 1))) ∧
    (∀ n, 0 < n → (optimal K (rationalGraph F t m) n ↔
      ∃ d, n=m*d ∧ HasSolution F K d)) := by
  letI : Nonempty (Label F) := node_nonempty _ _
  have h := change_profile hm ht (G:=G F) (K:=K)
    (c:=fun d => if HasSolution F K d then 0 else 1)
    (by intro d hd; dsimp only; split <;> decide) (fun _ hd => profile F K hd)
  exact ⟨h.1,h.2.1,fun n hn => by simpa [rationalGraph] using h.2.2 n hn⟩

end RankGap.Ternary.Compile
end
