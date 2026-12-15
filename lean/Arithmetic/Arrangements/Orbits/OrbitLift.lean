import Arithmetic.Arrangements.Orbits.OrbitPoint

/-!
The affine coordinates consist of the three moving matrices, two
arrows of comparison in each direction, and their common denominator.
-/
noncomputable section
namespace Orbit
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B : Fin 3 → Matrix J I K} {P : Fin 3 → Matrix J I R} {h : R}

abbrev Axis (I J : Type) := Fin 3 × J × I
abbrev Other (I J : Type) := (I × I) ⊕ (I × I) ⊕ (J × J) ⊕ (J × J) ⊕ Unit
abbrev Labels (I J : Type) := Axis I J ⊕ Other I J

def entries {T : Type} (N : Fin 3 → Matrix J I T) (x : Axis I J) :=
  N x.1 x.2.1 x.2.2

def marked (B : Fin 3 → Matrix J I K) : Labels I J → K :=
  Sum.elim (entries B) (fun _ => 0)

def letters (C : Comparison A P h) : Labels I J → R :=
  Sum.elim (entries P) (Sum.elim (fun x => C.F x.1 x.2)
    (Sum.elim (fun x => C.G x.1 x.2) (Sum.elim (fun x => C.U x.1 x.2)
      (Sum.elim (fun x => C.V x.1 x.2) (fun _ => h)))))

section Pull
variable {S : Type} [CommRing S] [Algebra K S] (f : S →ₐ[K] R)
  (hf : Function.Injective f) (C : Comparison A P h)
  (v : Labels I J → S) (hv : ∀ i, f (v i) = letters C i)

def readP (i : Fin 3) := Matrix.of (fun j k => v (Sum.inl (i,j,k)))
def readF := Matrix.of (fun i j => v (.inr (.inl (i,j))))
def readG := Matrix.of (fun i j => v (.inr (.inr (.inl (i,j)))))
def readU := Matrix.of (fun i j => v (.inr (.inr (.inr (.inl (i,j))))))
def readV := Matrix.of (fun i j => v (.inr (.inr (.inr (.inr (.inl (i,j)))))))
def readH := v (.inr (.inr (.inr (.inr (.inr ())))))

include hv hf in
theorem pull : Nonempty (Comparison A (readP v) (readH v)) := by
  have ef : (readF v).map f = C.F := Matrix.ext fun _ _ => hv _
  have eg : (readG v).map f = C.G := Matrix.ext fun _ _ => hv _
  have eu : (readU v).map f = C.U := Matrix.ext fun _ _ => hv _
  have ev : (readV v).map f = C.V := Matrix.ext fun _ _ => hv _
  have ep (i) : (readP v i).map f = P i := Matrix.ext fun _ _ => hv _
  have eh : f (readH v) = h := hv _
  refine ⟨⟨readF v,readG v,readU v,readV v,?_,?_,?_,?_,fun i => ?_,fun i => ?_⟩⟩
  all_goals apply Matrix.map_injective hf
  all_goals dsimp only
  · rw [map_product,ef,eg,C.FG,map_scale,map_id,eh]
  · rw [map_product,eg,ef,C.GF,map_scale,map_id,eh]
  · rw [map_product,eu,ev,C.UV,map_scale,map_id,eh]
  · rw [map_product,ev,eu,C.VU,map_scale,map_id,eh]
  · rw [map_product,map_product,eu,ep,ef,map_constant,C.forward]
  · rw [map_product,map_product,ev,ep,eg,map_constant,C.reverse]

end Pull

theorem at_zero [IsDomain R] (C : Comparison A P h) (hn : h ≠ 0)
    (hs : specializes (letters C) (marked B)) :
    ∃ r : ℕ, 0 < r ∧ Pre (r • cl (matrixRep A)) (r • cl (matrixRep B)) := by
  obtain ⟨X⟩ := affine hs
  obtain ⟨C'⟩ := pull X.toDomain X.inj C X.v X.fst
  have hh : X.toDomain (readH X.v) = h := X.fst _
  have h0 : readH X.v ≠ 0 := by intro e; exact hn (hh.symm.trans (by rw [e,map_zero]))
  exact by_domain B X.mark h0 (X.snd _) C' (fun _ _ _ => X.snd _)

end Orbit
