import Arithmetic.Arrangements.Orbits.OrbitPairs

/-! Two commuting operators with radical cube zero encode every triple. -/
noncomputable section
namespace Orbit.Radical
open RankLoop
abbrev Layer (U V : Type) := (Fin 3 × U) ⊕ V

def ix (i j : Fin 2) : Fin 3 := ⟨i.val+j.val, by omega⟩
def low (a : Fin 3) : Fin 2 := ⟨a.val-1, by omega⟩
def high (a : Fin 3) : Fin 2 := ⟨min a.val 1, by omega⟩

@[simp] theorem low_succ (i : Fin 2) : low i.succ = i := by ext; simp [low]
@[simp] theorem ix_slots (a : Fin 3) : ix (low a) (high a) = a := by
  ext; simp only [ix,low,high]; omega
theorem ix_comm (i j : Fin 2) : ix i j = ix j i := by ext; simp [ix,add_comm]
@[simp] theorem ix_encode (i j : Fin 2) :
    ix (low (ix i j)) (high (ix i j)) = ix i j := ix_slots _

variable {U V Y R : Type} [DecidableEq U]
section
variable [Zero R] [One R]

def encode (A : Fin 3 → Matrix V U R) : Pair (Layer U V) R :=
  fun i => Matrix.of fun a b =>
    match b with
    | .inr _ => 0
    | .inl (j,u) =>
      match a with
      | .inl (l,t) => if j = 0 ∧ l = i.succ ∧ t = u then 1 else 0
      | .inr v => if j = 0 then 0 else A (ix i (low j)) v u

def corner (B : Matrix V U R) : Matrix (Layer U V) (Layer U V) R :=
  Matrix.of fun a b =>
    match a,b with
    | .inr v,.inl (j,u) => if j = 0 then B v u else 0
    | _,_ => 0

theorem cast (K : Type) [Field K] (A : Fin 3 → Matrix V U ℤ) :
    RankHom.cast K (encode A) = encode (RankHom.cast K A) := by
  funext i
  ext (⟨j,u⟩|v) (⟨l,t⟩|w) <;> simp [RankHom.cast,encode]

theorem binary (n : ℕ) (M : RankHom.Support) : Binary (encode (RankHom.decode n M)) := by
  rintro i (⟨j,u⟩|v) (⟨l,t⟩|w) <;> simp only [encode,RankHom.decode,Matrix.of_apply] <;> (try split_ifs) <;> simp

end
variable [Fintype U] [Fintype V] [Ring R]

def pull {D : Type} [Fintype D] (M : Pair D R) (i : Fin 3) :=
  M (low i) * M (high i)

variable (A : Fin 3 → Matrix V U R) (M : Matrix Y (Layer U V) R)

theorem head (i : Fin 2) (y : Y) (u : U) :
    (M * encode A i) y (.inl (0,u)) = M y (.inl (i.succ,u)) := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,encode,ite_and]

theorem tail (i j : Fin 2) (y : Y) (u : U) :
    (M * encode A i) y (.inl (j.succ,u)) = ∑ v, M y (.inr v) * A (ix i j) v u := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,encode]

theorem foot (i : Fin 2) (y : Y) (v : V) : (M * encode A i) y (.inr v) = 0 := by
  simp [Matrix.mul_apply,encode]

theorem double (i j : Fin 2) :
    encode A i * encode A j = corner (A (ix i j)) := by
  ext a (⟨l,u⟩|v)
  · refine Fin.cases ?_ (fun k => ?_) l
    · rw [head]
      cases a <;> simp [encode,corner]
    · rw [tail]
      cases a <;> simp [encode,corner]
  · rw [foot]
    cases a <;> rfl

theorem commute (i j : Fin 2) : encode A i * encode A j = encode A j * encode A i := by
  rw [double,double,ix_comm]

theorem cube (i j l : Fin 2) : encode A i * encode A j * encode A l = 0 := by
  rw [double]
  ext a (⟨k,u⟩|v)
  · refine Fin.cases ?_ (fun b => ?_) k
    · rw [head]; cases a <;> simp [corner]
    · rw [tail]; cases a <;> simp [corner]
  · rw [foot]; rfl

theorem recover (i : Fin 3) : pull (encode A) i = corner (A i) := by
  rw [pull,double,ix_slots]

end Orbit.Radical
