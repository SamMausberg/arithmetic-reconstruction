import Arithmetic.Rank.Machines.RankClockSpaces
import Mathlib.Tactic.Linarith

/-!
The auxiliary time label is the product of Z^d - I for 1 ≤ d ≤ j.
Only a bounded initial segment of an orbit needs to satisfy the equations
in order to move this product across a linear map.
-/

namespace RankUniversal
open Module LinearMap
noncomputable section

variable {K W Y : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Y]
  [Module K Y]

def weight {R : Type*} [Ring R] (Z : R) : ℕ → R
  | 0 => 1
  | j+1 => weight Z j * (Z^(j+1)-1)

def deg : ℕ → ℕ
  | 0 => 0
  | j + 1 => deg j + (j + 1)

def budget (j : ℕ) := (j+1)^2

theorem deg_le (j : ℕ) : deg (j+1) ≤ budget j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [deg]
    unfold budget at *
    nlinarith only [ih]

theorem time_le (j : ℕ) : j+1 ≤ budget j := by
  unfold budget
  nlinarith

theorem budget_pos (j : ℕ) : 0 < budget j := (Nat.succ_pos _).trans_le (time_le j)

theorem budget_mono (j : ℕ) : budget j ≤ budget (j+1) := by
  unfold budget
  exact Nat.pow_le_pow_left (Nat.le_succ _) _

theorem degree_le (j : ℕ) : deg j ≤ budget j := by
  have h := deg_le j
  rw [deg] at h
  omega

def orbit (G : Submodule K W) (Z : End K W) (m : ℕ) : Submodule K W where
  carrier := {x | ∀ i < m, (Z^i) x ∈ G}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add]
    exact G.add_mem (hx i hi) (hy i hi)
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul]
    exact G.smul_mem c (hx i hi)

variable {G : Submodule K W} {Z : End K W} {S : End K Y} {x : W} {m j : ℕ}

theorem along (hx : x ∈ orbit G Z m) {i : ℕ} (hi : i < m) : (Z^i) x ∈ G := hx i hi

theorem origin (hx : x ∈ orbit G Z m) (hm : 0 < m) : x ∈ G := by
  simpa using along hx hm

theorem shift (hx : x ∈ orbit G Z m) (i : ℕ) :
    (Z^i) x ∈ orbit G Z (m-i) := by
  intro k hk
  rw [← End.mul_apply,← pow_add]
  exact along hx (by omega)

theorem orbit_succ (G : Submodule K W) (Z : End K W) (m : ℕ) :
    orbit G Z (m+1) = orbit G Z m ⊓ G.comap (Z^m) := by
  ext x
  constructor
  · intro h
    exact ⟨fun i hi => along h (by omega),along h (Nat.lt_succ_self _)⟩
  · rintro ⟨h,h'⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact along h hi
    · exact h'

theorem comap_loss [FiniteDimensional K W] (G : Submodule K W) (f : End K W) :
    finrank K W - finrank K (G.comap f) ≤ finrank K W - finrank K G := by
  let L := G.mkQ.comp f
  have hk : LinearMap.ker L = G.comap f := by
    ext x
    simp [L]
  have hd := finrank_range_add_finrank_ker L
  rw [hk] at hd
  have h₁ := (LinearMap.range L).finrank_le
  have h₂ := Submodule.finrank_quotient_add_finrank G
  omega

theorem orbit_loss [FiniteDimensional K W] (G : Submodule K W) (Z : End K W) (m : ℕ) :
    finrank K W - finrank K (orbit G Z m) ≤ m*(finrank K W-finrank K G) := by
  induction m with
  | zero =>
    have he : orbit G Z 0 = ⊤ := by ext x; simp [orbit]
    rw [he,finrank_top,Nat.sub_self,zero_mul]
  | succ m ih =>
    rw [orbit_succ,Nat.succ_mul]
    have h := RankClock.dim_restrict (orbit G Z m) (G.comap (Z^m))
    have h' := comap_loss G (Z^m)
    omega

def Intertwines (G : Submodule K W) (Z : End K W) (S : End K Y) (f : W →ₗ[K] Y) :=
  ∀ x ∈ G, f (Z x) = S (f x)

namespace Intertwines
variable {f : W →ₗ[K] Y} (h : Intertwines G Z S f)
include h

theorem power (hx : x ∈ orbit G Z m) {k : ℕ} (hk : k ≤ m) :
    f ((Z^k) x) = (S^k) (f x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,h _ (along hx hk),ih (by omega)]

theorem move (hx : x ∈ orbit G Z m) (hj : deg j ≤ m) :
    f (weight Z j x) = weight S j (f x) := by
  induction j generalizing x m with
  | zero => simp [weight]
  | succ j ih =>
    rw [deg] at hj
    rw [weight,weight,End.mul_apply,End.mul_apply,sub_apply,sub_apply,End.one_apply,
      End.one_apply,map_sub,map_sub,ih (shift hx (j+1)) (by omega),ih hx (by omega),
      h.power hx (by omega),map_sub]

theorem erase (hx : x ∈ orbit G Z m) (hj : deg j ≤ m) {a : ℕ}
    (ha : 0 < a) (haj : a ≤ j) (hzero : f ((Z^a) x - x) = 0) :
    f (weight Z j x) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [deg] at hj
    rw [weight,End.mul_apply,sub_apply,End.one_apply,map_sub,map_sub,
      h.move (shift hx (j+1)) (by omega),h.power hx (by omega),h.move hx (by omega)]
    rcases Nat.eq_or_lt_of_le haj with hlast|hold
    · subst a
      rw [map_sub,h.power hx (by omega),sub_eq_zero] at hzero
      rw [hzero,sub_self]
    · have hp := ih (by omega) (by omega)
      rw [h.move hx (by omega)] at hp
      have hc : Commute (weight S j) (S^(j+1)) := by
        suffices ∀ l, Commute (weight S l) S from (this j).pow_right _
        intro l
        induction l with
        | zero => exact Commute.one_left _
        | succ l ih' =>
          rw [weight]
          exact ih'.mul_left (((Commute.refl S).pow_left _).sub_left (Commute.one_left _))
      rw [← End.mul_apply,hc.eq,End.mul_apply,hp,map_zero,sub_zero]

end Intertwines

def twice (Z : End K W) : End K (W × W) := Z.prodMap Z

@[simp] theorem twice_apply (Z : End K W) (x y : W) :
    twice Z (x,y) = (Z x,Z y) := rfl

theorem twice_pow (Z : End K W) (m : ℕ) : (twice Z)^m = twice (Z^m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ',pow_succ',ih]; rfl

theorem twice_weight (Z : End K W) (j : ℕ) : weight (twice Z) j = twice (weight Z j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [weight,weight,ih,twice_pow]; rfl

theorem pair_orbit {y : W} (hx : x ∈ orbit G Z m) (hy : y ∈ orbit G Z m) :
    (x,y) ∈ orbit (G.prod G) (twice Z) m := by
  intro i hi
  rw [twice_pow,twice_apply]
  exact ⟨along hx hi,along hy hi⟩

end
end RankUniversal
