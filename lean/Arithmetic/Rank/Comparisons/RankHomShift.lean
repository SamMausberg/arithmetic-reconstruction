import Arithmetic.Rank.Comparisons.RankHomLine

/-!
A prescribed original tuple of tests can be recovered from three tests.
Two shifted inclusions give the diagonal chain and the third test reads
the chosen matrix on each diagonal coordinate.
-/
namespace RankHom.Three
open Module LinearMap
noncomputable section
open Classical
variable {K : Type*} [Field K] {Y P : Type} {m : ℕ}

abbrev Domain (m : ℕ) (P : Type) := Ports m × P
abbrev Codomain (m : ℕ) (P Y : Type) := (Ports (m+1) × P) ⊕ Y

def move (d : Bool) (x : Domain m P → K) (a : Codomain m P Y) : K :=
  match a with
  | .inl (j,p) =>
      if d then Fin.cases 0 (fun i => x (i,p)) j
      else Fin.lastCases 0 (fun i => -x (i,p)) j
  | .inr _ => 0

def shift (d : Bool) : (Domain m P → K) →ₗ[K] (Codomain m P Y → K) where
  toFun x := move d x
  map_add' x y := by
    funext a
    rcases a with ⟨j,p⟩|z
    · cases d
      · induction j using Fin.lastCases <;> simp [move,add_comm]
      · induction j using Fin.cases <;> simp [move]
    · simp [move]
  map_smul' r x := by
    funext a
    rcases a with ⟨j,p⟩|z
    · cases d
      · induction j using Fin.lastCases <;> simp [move]
      · induction j using Fin.cases <;> simp [move]
    · simp [move]

variable [Fintype P]
  (S : Ports m → Matrix Y P K)

def last : Matrix (Codomain m P Y) (Domain m P) K :=
  Matrix.of fun a p => a.elim (fun _ => 0) (fun y => S p.1 y p.2)

def triple (t : Fin 3) : Matrix (Codomain m P Y) (Domain m P) K :=
  if t = 0 then (shift true).toMatrix'
  else if t = 1 then (shift false).toMatrix'
  else last S

theorem triple_zero (x : Domain m P → K) :
    (triple S 0).mulVecLin x = move true x := by
  have he : triple S 0 = (shift true).toMatrix' := if_pos rfl
  rw [he]
  exact congrArg (fun f : (Domain m P → K) →ₗ[K] (Codomain m P Y → K) => f x)
    (Matrix.toLin'_toMatrix' (shift true))

theorem triple_one (x : Domain m P → K) :
    (triple S 1).mulVecLin x = move false x := by
  have he : triple S 1 = (shift false).toMatrix' := by simp [triple]
  rw [he]
  exact congrArg (fun f : (Domain m P → K) →ₗ[K] (Codomain m P Y → K) => f x)
    (Matrix.toLin'_toMatrix' (shift false))

theorem in_chain (x : Ports m → Domain m P → K) :
    x ∈ chain m (triple S) ↔
      ∀ i : Fin m, (move true (x i.castSucc) : Codomain m P Y → K) +
        move false (x i.succ) = 0 := by
  change (∀ i : Fin m, (triple S 0).mulVecLin (x i.castSucc) +
    (triple S 1).mulVecLin (x i.succ) = 0) ↔ _
  simp_rw [triple_zero,triple_one]

end
end RankHom.Three
