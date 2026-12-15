import Arithmetic.Foundations.Completion.RankDefect

/-! A family of commuting square-zero maps. The image of the tail product
is stable under the first operator, so each factor at least halves the dimension. -/
namespace SquareZero
open Module RankDefect

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def outputs : List (V →ₗ[K] V) → Submodule K V
  | [] => ⊤
  | X :: xs => (outputs xs).map X

def run : List (V →ₗ[K] V) → V → V
  | [], v => v
  | X :: xs, v => X (run xs v)

theorem evaluation (xs : List (V →ₗ[K] V)) (v : V) : run xs v ∈ outputs xs := by
  induction xs with
  | nil => exact Submodule.mem_top
  | cons X xs ih => exact ⟨run xs v, ih, rfl⟩

theorem stable (X : V →ₗ[K] V) (xs : List (V →ₗ[K] V))
    (h : ∀ Y ∈ xs, ∀ v, X (Y v) = Y (X v)) :
    (outputs xs).map X ≤ outputs xs := by
  induction xs with
  | nil => exact le_top
  | cons Y ys ih =>
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨X w, ?_, (h Y List.mem_cons_self w).symm⟩
    exact ih (fun T ht => h T (List.mem_cons_of_mem Y ht)) ⟨w, hw, rfl⟩

variable [FiniteDimensional K V]

theorem half (X : V →ₗ[K] V) (B : Submodule K V) (st : B.map X ≤ B)
    (sq : ∀ v, X (X v) = 0) : 2 * size (B.map X) ≤ size B := by
  have zero : imageStep X B 2 = ⊥ := by
    apply le_bot_iff.mp
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨v, _, rfl⟩ := hw
    exact (Submodule.mem_bot K).mpr (sq v)
  have h := rank_chord X B 1 1
  rw [sup_eq_left.mpr st] at h
  have z : size (imageStep X B (1+1)) = 0 := by
    change size (imageStep X B 2) = 0
    rw [zero]
    simp [size]
  rw [z] at h
  simp only [Nat.cast_one] at h
  change 2 * size (imageStep X B 1) ≤ size B
  linarith

theorem dimension (xs : List (V →ₗ[K] V))
    (sq : ∀ X ∈ xs, ∀ v, X (X v) = 0)
    (comm : xs.Pairwise (fun X Y => ∀ v, X (Y v) = Y (X v))) :
    2 ^ xs.length * size (outputs xs) ≤ (finrank K V : ℤ) := by
  induction xs with
  | nil => simp [outputs, size]
  | cons X xs ih =>
    obtain ⟨hc, ht⟩ := List.pairwise_cons.mp comm
    have hs := half X (outputs xs) (stable X xs hc) (sq X List.mem_cons_self)
    have prev := ih (fun Y h => sq Y (List.mem_cons_of_mem X h)) ht
    rw [List.length_cons, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (show (0:ℤ) ≤ 2^xs.length by positivity)).trans prev

theorem vanishes (xs : List (V →ₗ[K] V))
    (sq : ∀ X ∈ xs, ∀ v, X (X v) = 0)
    (comm : xs.Pairwise (fun X Y => ∀ v, X (Y v) = Y (X v)))
    (small : finrank K V < 2^xs.length) (v : V) : run xs v = 0 := by
  have h := dimension xs sq comm
  have hh : (finrank K V : ℤ) < 2^xs.length := by exact_mod_cast small
  have t : size (outputs xs) < 1 := by
    by_contra! bad
    have l := mul_le_mul_of_nonneg_left bad (show (0:ℤ) ≤ 2^xs.length by positivity)
    linarith
  unfold size at t
  have z : finrank K (outputs xs) = 0 := by omega
  have bot := Submodule.finrank_eq_zero.mp z
  have hv := evaluation xs v
  rw [bot] at hv
  exact hv

theorem five (xs : List (V →ₗ[K] V)) (count : xs.length = 5)
    (sq : ∀ X ∈ xs, ∀ v, X (X v) = 0)
    (comm : xs.Pairwise (fun X Y => ∀ v, X (Y v) = Y (X v)))
    (small : finrank K V ≤ 31) (v : V) : run xs v = 0 :=
  vanishes xs sq comm (by rw [count]; omega) v

end SquareZero
