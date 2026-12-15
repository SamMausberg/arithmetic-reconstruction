import Arithmetic.Rank.Operators.RankRatioBasic
import Arithmetic.Rank.Decidability.RankSigmaValues

/-!
The integer input-output rank pairs form an additive monoid. This
lets us interpolate every rational ratio between two realizable ones.
-/
namespace RankRatio
open RankLinear RankUniversal.Postfix
noncomputable section
variable {K I J β γ : Type*} [Field K]

def join (A : Mat K (I × β)) (B : Mat K (I × γ)) : Mat K (I × (β ⊕ γ)) :=
  let e := Equiv.prodSumDistrib I β γ
  Matrix.reindex e.symm e.symm (Matrix.fromBlocks A 0 0 B)

theorem amp_join (F : Op K I J) (A : Mat K (I × β)) (B : Mat K (I × γ)) :
    amp _ F (join A B) = join (amp β F A) (amp γ F B) := by
  ext i j
  rcases i with ⟨i,u|u⟩ <;> rcases j with ⟨j,v|v⟩
  · rfl
  · change F 0 i j = 0
    rw [map_zero,Matrix.zero_apply]
  · change F 0 i j = 0
    rw [map_zero,Matrix.zero_apply]
  · rfl

variable [Fintype I] [Fintype J] [Fintype β] [Fintype γ]

theorem join_rank (A : Mat K (I × β)) (B : Mat K (I × γ)) :
    (join A B).rank = A.rank + B.rank := by
  rw [join,Matrix.rank_reindex,NCPoly.rank_fromBlocks]

namespace pairSet
variable {F : Op K I J} {a b c d : ℕ}

theorem add (h : pairSet F a b) (g : pairSet F c d) : pairSet F (a+c) (b+d) := by
  obtain ⟨n,A,rfl,rfl⟩ := h
  obtain ⟨m,B,rfl,rfl⟩ := g
  have he := pair F (join A B)
  rw [amp_join,join_rank,join_rank] at he
  exact he

theorem times (h : pairSet F a b) (n : ℕ) : pairSet F (n*a) (n*b) := by
  induction n with
  | zero =>
    exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ih.add h

theorem mem (h : pairSet F a b) (ha : 0 < a) : (b:ℝ)/a ∈ values F := by
  obtain ⟨n,A,rfl,rfl⟩ := h
  exact value F A ha

end pairSet

theorem interpolate {F : Op K I J} {x y z : ℝ} (hx : x ∈ values F)
    (hz : z ∈ values F) (hy : RationalValue y) (hxy : x < y) (hyz : y < z) :
    y ∈ values F := by
  obtain ⟨_,_,A,hA,rfl⟩ := hx
  obtain ⟨_,_,B,hB,rfl⟩ := hz
  obtain ⟨m,n,hn,rfl⟩ := hy
  let a := A.rank
  let b := (amp _ F A).rank
  let c := B.rank
  let d := (amp _ F B).rank
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hxy hyz
  have h₁ : b*n < m*a := by exact_mod_cast hxy
  have h₂ : m*c < d*n := by exact_mod_cast hyz
  let p := d*n-m*c
  let q := m*a-b*n
  have hp : 0 < p := Nat.sub_pos_of_lt h₂
  have hq : 0 < q := Nat.sub_pos_of_lt h₁
  have hl : 0 < p*a+q*c := add_pos (Nat.mul_pos hp hA) (Nat.mul_pos hq hB)
  have he : (m:ℝ)/n = ((p*b+q*d:ℕ):ℝ)/(p*a+q*c:ℕ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold p q
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁.le,Nat.cast_sub h₂.le]
    ring
  rw [he]
  exact (((pair F A).times p).add ((pair F B).times q)).mem hl

end
end RankRatio
