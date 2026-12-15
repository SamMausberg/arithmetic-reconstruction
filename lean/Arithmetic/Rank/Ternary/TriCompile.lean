import Arithmetic.Rank.Ternary.TriArithmetic
import Arithmetic.Rank.Ternary.TriSupport

/-!
# A single switch for a finite system

Each matrix entry F is checked by the equality F=zF. In an exact
representation z vanishes. The approximate assignment instead uses z=1
and exact values for every polynomial wire, so its only errors are the
two rank-one switch comparisons.
-/

namespace RankGap.Ternary.Compile

open Module Transfer NCPoly Arithmetic

variable {Γ σ τ R K V : Type*} (F : Matrix σ τ (Expr Γ))

abbrev Index :=
  (Σ i : σ × τ, Fin (rules (F i.1 i.2)).length) ⊕ (σ × τ) ⊕ Switch.Test

def test (a : Expr Γ) : Gate (Token Γ) := ⟨.mul,sw,Arithmetic.wire a,Arithmetic.wire a⟩

def circuit : Circuit (Token Γ) (Index F)
  | .inl ⟨i,j⟩ => (rules (F i.1 i.2)).get j
  | .inr (.inl i) => test (F i.1 i.2)
  | .inr (.inr j) => Switch.gates reg sw j

theorem evaluate [Ring R] (Y : Token Γ → R) (h : Sat (circuit F) Y) (i : σ) (j : τ) :
    Y (.inl (F i j)) = eval (input Y) (F i j) := by
  apply Arithmetic.read
  intro g hg
  obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hg
  exact h (.inl ⟨(i,j),n⟩)

theorem exact_assignment [Ring R] (X : Γ → R) (h : ∀ i j, eval X (F i j) = 0) :
    Sat (circuit F) (assign X 0 Switch.disabled) := by
  rintro (⟨i,j⟩|⟨i,j⟩|e)
  · exact rules_ok X 0 Switch.disabled _ _ (List.get_mem _ j)
  · change eval X (F i j) - 0 * eval X (F i j) = 0
    rw [h i j,mul_zero,sub_zero]
  · exact Switch.allow_zero (ι:=reg) (z:=sw) (Y:=assign X 0 Switch.disabled)
      (fun _ => rfl) rfl e

theorem recovered [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Y : Token Γ → End K V) (h : Sat (circuit F) Y) :
    ∀ i j, eval (input Y) (F i j) = 0 := by
  have z : Y (.inr none) = 0 := Switch.force_zero reg sw Y (fun e => h (.inr (.inr e)))
  intro i j
  have e : Y (.inl (F i j)) - Y (.inr none) * Y (.inl (F i j)) = 0 :=
    h (.inr (.inl (i,j)))
  rwa [z,zero_mul,sub_zero,evaluate F Y h i j] at e

theorem approximate_assignment [Field K] {N : ℕ} (hN : 0 < N)
    (X : Γ → End K (Fin N → K)) :
    Approx (circuit F) (assign X 1 (Switch.enabled K N)) 1 := by
  rintro (⟨i,j⟩|⟨i,j⟩|e)
  · have a : (circuit F (.inl ⟨i,j⟩)).residual (assign X 1 (Switch.enabled K N)) = 0 :=
      rules_ok X 1 (Switch.enabled K N) _ _ (List.get_mem _ j)
    rw [a,rk_zero]
    exact Nat.zero_le _
  · change rk (eval X (F i j) - 1 * eval X (F i j)) ≤ 1
    rw [one_mul,sub_self,rk_zero]
    exact Nat.zero_le _
  · exact Switch.allow_one hN (ι:=reg) (z:=sw) (Y:=assign X 1 (Switch.enabled K N))
      (fun _ => rfl) rfl e

noncomputable section

variable [Fintype σ] [Fintype τ]

abbrev Wire := Support.Wire (circuit F)

abbrev Label := Node (Wire F) (Index F)

def program : Circuit (Wire F) (Index F) := Support.small (circuit F)
def G : SimpleGraph (Label F) := graph (program F)

theorem representations [Field K] (N : ℕ) :
    Solvable (program F) K N ↔ ∃ X : Γ → End K (Fin N → K), ∀ i j, eval X (F i j) = 0 := by
  unfold Solvable program
  rw [Support.sat_iff]
  constructor
  · rintro ⟨Y,h⟩
    exact ⟨input Y,recovered F Y h⟩
  · rintro ⟨X,h⟩
    exact ⟨_,exact_assignment F X h⟩

theorem one_error (K : Type*) [Field K] {N : ℕ} (hN : 0 < N) :
    ∃ Y : Wire F → End K (Fin N → K), Approx (program F) Y 1 := by
  let X : Γ → End K (Fin N → K) := fun _ => 0
  exact ⟨_,Support.app_restrict (circuit F) _ (approximate_assignment F hN X)⟩

end
end RankGap.Ternary.Compile
