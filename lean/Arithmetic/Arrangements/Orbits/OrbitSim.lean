import Arithmetic.Arrangements.Orbits.OrbitTheorem
import Arithmetic.Arrangements.Orbits.OrbitAffine
import Arithmetic.Rank.Comparisons.RankModRecovery

/-! Simultaneous-similarity orbit closures and polynomial substitution. -/
noncomputable section
namespace Orbit
open RankLoop Virtual MvPolynomial

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

abbrev LoopAxis (D : Type) := Fin 2 × D × D
def pairEntries (M : Pair D K) (x : LoopAxis D) := M x.1 x.2.1 x.2.2

def SimClosure (M N : Pair D K) : Prop :=
  ∀ p : MvPolynomial (LoopAxis D) K,
    (∀ (g : (Matrix D D K)ˣ), aeval (pairEntries (fun i => g.val * M i * g.inv)) p = 0) →
      aeval (pairEntries N) p = 0

def StableSim (M N : Pair D K) : Prop :=
  ∃ (k : ℕ), 0 < k ∧ ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (Z : Pair U K),
    SimClosure (plus (copies (Fin k) M) Z) (plus (copies (Fin k) N) Z)

structure Recovery where
  pull : ∀ {R D : Type} [CommRing R] [Fintype D] [DecidableEq D],
    Pair D R → Fin 3 → Matrix D D R
  map : ∀ {R S D : Type} [CommRing R] [CommRing S] [Fintype D] [DecidableEq D]
    (f : R →+* S) (M : Pair D R) i,
    (pull M i).map f = pull (fun j => (M j).map f) i
  commute : ∀ {R D : Type} [CommRing R] [Fintype D] [DecidableEq D]
    {M N : Pair D R} {p : Matrix D D R}, (∀ i, p * M i = N i * p) →
      ∀ i, p * pull M i = pull N i * p
  add : ∀ {R D E : Type} [CommRing R] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (M : Pair D R) (N : Pair E R) i,
    pull (plus M N) i = plus (pull M) (pull N) i
  power : ∀ {R D : Type} [CommRing R] [Fintype D] [DecidableEq D]
    (M : Pair D R) (k : ℕ) i, pull (copies (Fin k) M) i = copies (Fin k) (pull M) i

namespace Recovery
def generic (D K : Type) [Field K] : Pair D (MvPolynomial (LoopAxis D) K) :=
  fun i => Matrix.of fun j k => X (i,j,k)

variable (F : Recovery)
def coords (D K : Type) [Field K] [Fintype D] [DecidableEq D] :=
  entries (F.pull (generic D K))

theorem subst (M : Pair D K) (p : MvPolynomial (Axis D D) K) :
    aeval (R:=K) (pairEntries M) (aeval (F.coords D K) p) =
    aeval (entries (F.pull M)) p := by
  rw [evaluate]
  let f := (aeval (R:=K) (pairEntries M)).toRingHom
  have hf : (fun i => (generic D K i).map f) = M := by
    funext i
    ext j k
    exact aeval_X _ _
  have he : (fun x => aeval (R:=K) (pairEntries M) (F.coords D K x)) =
      entries (F.pull M) := by
    funext x
    have h := F.map f (generic D K) x.1
    rw [hf] at h
    exact Matrix.ext_iff.mpr h x.2.1 x.2.2
  rw [he]

theorem closure {M N : Pair D K} (h : SimClosure M N) :
    Closure (F.pull M) (F.pull N) := by
  intro p hp
  rw [← F.subst]
  apply h
  intro g
  rw [F.subst]
  let X := fun i => g.val * M i * g.inv
  have hc : ∀ i, g.val * M i = X i * g.val := fun i => by
    unfold X
    rw [Matrix.mul_assoc (g.val * M i),g.inv_val,Matrix.mul_one]
  have ht : F.pull X = fun i => g.val * F.pull M i * g.inv := by
    funext i
    rw [F.commute hc,Matrix.mul_assoc,g.val_inv,Matrix.mul_one]
  change aeval (entries (F.pull X)) p = 0
  rw [ht]
  exact hp _ _ g.isUnit (g⁻¹).isUnit

theorem geometric {M N : Pair D K} (h : StableSim M N) :
    Geometric (F.pull M) (F.pull N) := by
  obtain ⟨k,hk,U,_,_,Z,hz⟩ := h
  refine ⟨k,hk,U,U,inferInstance,inferInstance,inferInstance,inferInstance,F.pull Z,?_⟩
  have he (X : Pair D K) :
      F.pull (plus (copies (Fin k) X) Z) = plus (copies (Fin k) (F.pull X)) (F.pull Z) := by
    funext i
    rw [F.add,show F.pull (copies (Fin k) X) = _ from funext (F.power X k)]
  rw [← he,← he]
  exact F.closure hz

end Recovery
end Orbit
