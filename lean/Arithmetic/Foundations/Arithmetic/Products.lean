import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Products

theorem cyclic_line {k : Type*} [Field k] {ι : Type*} (x v : ι → k)
    (j : ι) (hj : v j ≠ 0)
    (eqn : ∀ i, v j * x i = v i * x j) :
    ∃ c : k, ∀ i, x i = v i * c := by
  refine ⟨x j / v j, fun i => ?_⟩
  rw [← mul_div_assoc]
  exact (eq_div_iff hj).2 (by rw [mul_comm, eqn])

theorem excess (g r s u i b a : ℕ)
    (genericRank : a + i = 2*g)
    (common : b + (r+s-u) + (i-u) = g)
    (h : u ≤ i) (k : u ≤ r) (h' : u ≤ s) :
    i+b+r+s = g+2*u ∧ a-b+2*u = g+r+s ∧ b ≤ a := by
  omega

theorem digit (p l h u v : ℕ) (hp : 2 ≤ p) (hu : u < p) (hv : v < p) :
    l+p*h = l+h+(p-1)*h ∧ u+v+(p-1)*h < l+p*h+(p*p-1) := by
  have he : (p-1)*h + h = p*h := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hs : 2*p ≤ p*p := Nat.mul_le_mul_right p hp
  omega

theorem productRank (e o : ℕ) :
    (e+o)*(e+o) = (e+o)*e+e*o+o*o := by ring

theorem oddLoss (u v : ℕ) :
    (u+1)/2 + (v+1)/2 =
      (u+v+1)/2 + (if u%2 = 1 ∧ v%2 = 1 then 1 else 0) := by
  split <;> omega


def imageSize (ds : List ℕ) (w t : ℕ) : ℕ :=
  match ds with
  | [] => 0
  | d :: ls => min w (d-t) + imageSize ls w t

def tailCount (ds : List ℕ) (t : ℕ) : ℕ :=
  match ds with
  | [] => 0
  | d :: ls => (if t < d then 1 else 0) + tailCount ls t

def recover (F : ℕ → ℕ) (w t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => F t - F (t+1) + recover F w (t+w) j

theorem window (ds : List ℕ) (w t : ℕ) :
    imageSize ds w t - imageSize ds w (t+1) + tailCount ds (t+w) =
      tailCount ds t ∧ imageSize ds w (t+1) ≤ imageSize ds w t := by
  induction ds with
  | nil => simp [imageSize, tailCount]
  | cons d ls ih =>
    simp only [imageSize, tailCount]
    split_ifs <;> omega

theorem invert (ds : List ℕ) (w t j : ℕ)
    (bound : ∀ d ∈ ds, d ≤ t + j*w) :
    recover (imageSize ds w) w t j = tailCount ds t := by
  induction j generalizing t with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at bound
    simp only [recover]
    induction ds with
    | nil => rfl
    | cons d ls ih =>
      have hd := bound d (by simp)
      have rest := ih (fun x hx => bound x (by simp [hx]))
      simp [tailCount, Nat.not_lt.mpr hd, ← rest]
  | succ j ih =>
    have h : ∀ d ∈ ds, d ≤ t+w+j*w := by
      intro d hd
      have h := bound d hd
      rw [Nat.succ_mul] at h
      omega
    rw [recover, ih (t+w) h]
    exact (window ds w t).1


end Products
