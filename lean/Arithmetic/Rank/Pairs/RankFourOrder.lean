import Arithmetic.Rank.Pairs.RankFourFrame

/-!
For four labels the dimension of the first source bounds the test
dimension. Complementary probes of this bounded size already imply all
rank comparisons, including unrestricted rectangular tests.
-/
noncomputable section
namespace RankFour
open Matrix Module RankLoop

variable {D K : Type} [Field K] [Fintype D] [DecidableEq D]

def All (A B : Arrangement D K) : Prop :=
  ∀ (Y Z : Type) [Fintype Y] [Fintype Z] (T : Fin 4 → Matrix Y Z K), d B T ≤ d A T

def UpTo (A B : Arrangement D K) (m : ℕ) : Prop :=
  ∀ n, n ≤ m → ∀ T : Arrangement (Fin n) K, Complementary T → d B T ≤ d A T

def Normalized (A B : Arrangement D K) (m : ℕ) : Prop :=
  ∀ n, n ≤ m → ∀ T : Matrix (Fin n) (Fin n) K, Position T →
    d B (probes T) ≤ d A (probes T)

variable {A : Matrix D D K} (B : Matrix D D K)

theorem normalized (h : Position A) :
    Normalized (frame A) (frame B) (Fintype.card D) ↔ RankLoop.Order (pair A) (pair B) := by
  rw [←bound B h]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun T =>
    forall_congr' fun _ => ?_
  have hA := defect A T
  have hB := defect B T
  omega

theorem order (h : Position A) :
    All (frame A) (frame B) ↔ Normalized (frame A) (frame B) (Fintype.card D) :=
  ⟨fun H _ _ _ _ => H _ _ _,fun H _ _ _ _ => forward ((normalized B h).mp H)⟩

theorem threshold (h : Position A) :
    All (frame A) (frame B) ↔ UpTo (frame A) (frame B) (Fintype.card D) :=
  ⟨fun H _ _ _ _ => H _ _ _,fun H => (order B h).mpr fun n hn _ ht =>
    H n hn _ ((probes_iff _).mpr ht)⟩

end RankFour
