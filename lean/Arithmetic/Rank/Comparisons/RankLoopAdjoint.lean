import Arithmetic.Rank.Comparisons.RankLoopRows
import Arithmetic.Rank.Comparisons.RankLoopTests

/-!
Right adjoint to the two-loop encoding, evaluated at an arbitrary target.
The spaces are the images of the two quiver projectives under Hom(−,X).
-/
namespace RankLoop
noncomputable section
open Module
open scoped Matrix
variable {K : Type*} [Field K] {U V Y : Type} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype Y]

variable (X : Pair Y K) {t : K} {p p' : Track Y K} {q q' : Fin 3 → Track Y K}

theorem valid_zero : Valid X t 0 0 := by simp [Valid]

variable {X} in
theorem Valid.add (hp : Valid X t p q) (hp' : Valid X t p' q') :
    Valid X t (p+p') (q+q') := by
  simp only [Valid,Pi.add_apply,Matrix.mulVec_add,smul_add,hp.1,hp'.1,zero_add,
    hp.2.1,hp'.2.1,hp.2.2.1,hp'.2.2.1,hp.2.2.2.1,hp'.2.2.2.1,
    hp.2.2.2.2,hp'.2.2.2.2,and_self,forall_const]

variable {X} in
theorem Valid.smul (hp : Valid X t p q) (a : K) :
    Valid X t (a • p) (a • q) := by
  simp only [Valid,Pi.smul_apply,Matrix.mulVec_smul,smul_comm t a,hp.1,smul_zero,
    hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,and_self,forall_const]

def Sink : Submodule K (Track Y K) where
  carrier := {p | Valid X 0 p 0}
  zero_mem' := valid_zero X
  add_mem' := fun h h' => by simpa only [add_zero] using Valid.add h h'
  smul_mem' := fun a _ h => by simpa only [smul_zero] using Valid.smul h a

def Source : Submodule K (Track Y K × (Fin 3 → Track Y K)) where
  carrier := {p | Valid X 1 p.1 p.2 ∧ ∀ i, p.2 i ∈ Sink X}
  zero_mem' := ⟨valid_zero X,fun _ => (Sink X).zero_mem⟩
  add_mem' := fun h h' =>
    ⟨Valid.add h.1 h'.1,fun i => (Sink X).add_mem (h.2 i) (h'.2 i)⟩
  smul_mem' := fun a _ h =>
    ⟨Valid.smul h.1 a,fun i => (Sink X).smul_mem a (h.2 i)⟩

def probe (i : Fin 3) : Source X →ₗ[K] Sink X where
  toFun p := ⟨p.val.2 i,p.property.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


end
end RankLoop
