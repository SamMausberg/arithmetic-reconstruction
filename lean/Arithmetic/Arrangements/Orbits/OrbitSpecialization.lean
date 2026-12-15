import Arithmetic.Arrangements.Orbits.OrbitJet

/-!
An infinitesimal witness with a common factor h suffices for a
virtual exact sequence after a positive number of copies.
-/
noncomputable section
namespace Orbit
open Module
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure Comparison (A : Fin 3 → Matrix J I K) (P : Fin 3 → Matrix J I R) (h : R) where
  F : Matrix I I R
  G : Matrix I I R
  U : Matrix J J R
  V : Matrix J J R
  FG : F * G = h • (1 : Matrix I I R)
  GF : G * F = h • (1 : Matrix I I R)
  UV : U * V = h • (1 : Matrix J J R)
  VU : V * U = h • (1 : Matrix J J R)
  forward : ∀ i, U * constant R A i = P i * F
  reverse : ∀ i, V * P i = constant R A i * G

variable {A : Fin 3 → Matrix J I K} {P : Fin 3 → Matrix J I R} (D : Jet R)
  (W : Comparison A P D.h)

def make (i : Fin 3) : Square (D.factor K W.F W.G W.FG W.GF)
    (D.factor K W.U W.V W.UV W.VU) where
  c := act K R (constant R A i)
  d := act K R (P i)
  left := act K D.H (A i)
  right := act K D.H (P i)
  f x := by
    change W.U.mulVec ((constant R A i).mulVec x) = (P i).mulVec (W.F.mulVec x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,W.forward]
  g x := by
    change W.V.mulVec ((P i).mulVec x) = (constant R A i).mulVec (W.G.mulVec x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,W.reverse]
  retract x := by
    rw [const_act]
    funext j
    change D.proj K (∑ k, A i j k • x k) = ∑ k, A i j k • D.proj K (x k)
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  inclusion y := by
    funext j
    change D.inc K (∑ k, P i j k • y k) = ∑ k, P i j k • D.inc K (y k)
    rw [map_sum]
    rfl

variable [Module.Finite K R]

include W in
theorem special (B : Fin 3 → Matrix J I K) (m : Ideal R) {q : ℕ} (nil : m ^ q = ⊥)
    (res : ∀ i j k, P i j k - algebraMap K R (B i j k) ∈ m) :
    ∃ r : ℕ, 0 < r ∧ Pre (r • cl (matrixRep A)) (r • cl (matrixRep B)) := by
  refine ⟨finrank K D.H,finrank_pos_iff.mpr (D.ne),?_⟩
  have hd : ∀ a ∈ m ^ q, ∀ v : D.H, a • v = 0 := by
    intro a ha v
    rw [nil,Ideal.mem_bot] at ha
    rw [ha,zero_smul]
  have h : Pre (cl (tensor K D.H A)) (cl (tensor K D.H P)) := Square.pre (make D W)
  rw [cl_tensor] at h
  exact h.trans (filtered P B m res q hd)

end Orbit
