import Arithmetic.Bases.Binary.RotaBinVertex
import Arithmetic.Bases.Binary.RotaBinAlt

/-!
# Five coordinate slots as a subset-sum check

Five powers of two, with exponents from zero through four, sum to 31
exactly when the exponents are distinct. Their sum is never 63. This
lets two such checks share one bit position with radix 32.
-/
open Matrix Finset
namespace Rota.Field5.Binary
open Expansion
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def weight (i : Idx) : ℕ := 1 <<< i.val

def total (w : Word) : ℕ :=
  weight (w 0) + weight (w 1) + weight (w 2) + weight (w 3) + weight (w 4)

private theorem word_check (w : Word) :
    (wordSign w = 0 ∨ wordSign w = 1 ∨ wordSign w = -1) ∧
    (wordSign w ≠ 0 ↔ total w = 31) ∧ total w ≤ 80 ∧ total w ≠ 63 := by
  have h : ∀ a b c d e : Idx, let v : Word := ![a,b,c,d,e]
      (wordSign v = 0 ∨ wordSign v = 1 ∨ wordSign v = -1) ∧
      (wordSign v ≠ 0 ↔ total v = 31) ∧ total v ≤ 80 ∧ total v ≠ 63 := by
    decide +kernel
  have hw : (![(w 0),w 1,w 2,w 3,w 4] : Word) = w := by
    funext i
    fin_cases i <;> rfl
  simpa only [hw] using h (w 0) (w 1) (w 2) (w 3) (w 4)

theorem sign_one {w : Word} (h : wordSign w ≠ 0) : (wordSign w : K) = 1 := by
  rcases (word_check w).1 with he|he|he
  · exact False.elim (h he)
  · rw [he,Int.cast_one]
  · rw [he,Int.cast_neg,Int.cast_one]
    decide

theorem sign_pair (x y : Word) :
    (wordSign x : K) * (wordSign y : K) =
      scalar (decide (32*total x + total y = 1023)) := by
  have h : 32*total x + total y = 1023 ↔ wordSign x ≠ 0 ∧ wordSign y ≠ 0 := by
    rw [(word_check x).2.1,(word_check y).2.1]
    obtain ⟨h1,h2⟩ := (word_check y).2.2
    omega
  by_cases hx : wordSign x = 0
  · simp [h,hx]
  by_cases hy : wordSign y = 0
  · simp [h,hy]
  simp [h,hx,hy,sign_one hx,sign_one hy]

theorem co_one {w h : Word} (hh : h ∈ admissible id w)
    {a : Choices} (ha : a ∈ assignments id w h) : (coef id w h a : K) = 1 := by
  have hp := permList_bijective h (List.mem_filter.mp hh).1
  let p := Equiv.ofBijective h hp
  have hn : wordSign h ≠ 0 := by
    change wordSign p ≠ 0
    rw [wordSign_perm]
    exact Units.ne_zero _
  have hc : ∀ i, rowSign i (w i) (h i) (a i) ≠ 0 := by
    simp only [assignments, tuples, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨a₀,h₀,a₁,h₁,a₂,h₂,a₃,h₃,a₄,h₄,rfl⟩ := ha
    have hn' {i : Idx} {d : Pair} (hd : d ∈ rowChoices (id i) (w i) (h i)) :
        rowSign i (w i) (h i) d ≠ 0 := of_decide_eq_true (List.mem_filter.mp hd).2
    intro i
    fin_cases i
    · exact hn' h₀
    · exact hn' h₁
    · exact hn' h₂
    · exact hn' h₃
    · exact hn' h₄
  rw [coef_eq,Int.cast_mul,sign_one hn,one_mul,Int.cast_prod]
  exact prod_eq_one (fun i _ ↦ sign_one (hc i))

end Rota.Field5.Binary
