import Arithmetic.Rank.Comparisons.RankLoopCorner
import Arithmetic.Rank.Comparisons.RankHomOrder

/-!
Realizing matrix polynomial tests on a pair by finite-dimensional
targets. The word space itself is infinite. The space of observed
trajectories is the sum of finitely many finite-dimensional images.
-/
noncomputable section
namespace Orbit.Words
open RankLoop RankHom Module LinearMap
abbrev Word := List (Fin 2)
variable {K : Type} [Field K] {D ι Y Z : Type}
   [Fintype D] [DecidableEq D] [Fintype ι] [Fintype Y]

def value (A : Pair D K) (w : Word) : Matrix D D K := (w.map A).prod

def Tests (A B : Pair D K) := ∀ (ι : Type) [Fintype ι] (w : ι → Word),
    Pencils (value A ∘ w) (value B ∘ w)

variable (A : Pair D K) (w : ι → Word) (T : ι → Matrix Y Z K)
@[simp] theorem nil : value A [] = 1 := rfl
theorem append (l : Word) (a : Fin 2) : value A (l ++ [a]) = value A l * A a := by
  simp [value]

abbrev Null := ker (obstruction (value A ∘ w) T)
abbrev Path (Y K : Type) := Word → Y → K
def record (j : D) : Null A w T →ₗ[K] Path Y K where
  toFun q l y := (q.val * value A l) y j
  map_add' q p := by funext l y; simp [Matrix.add_mul]
  map_smul' c q := by funext l y; simp [Matrix.smul_mul]

def space := ⨆ j : D, LinearMap.range (record A w T j)

instance finite_space : Module.Finite K (space A w T) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_iSup _ fun _ =>
    Module.Finite.iff_fg.mp (by infer_instance))

theorem recorded (j : D) (q : Null A w T) : record A w T j q ∈ space A w T :=
  (le_iSup (fun a => LinearMap.range (record A w T a)) j) ⟨q,rfl⟩

def shift (i : Fin 2) : Path Y K →ₗ[K] Path Y K where
  toFun p l := p (l ++ [i])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_record (i : Fin 2) (j : D) (q : Null A w T) :
    shift i (record A w T j q) = ∑ k, A i k j • record A w T k q := by
  funext l y
  simp only [shift,record,LinearMap.coe_mk,AddHom.coe_mk,append,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,←Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem invariant (i : Fin 2) {x} (h : x ∈ space A w T) : shift i x ∈ space A w T := by
  refine Submodule.iSup_induction (fun j => LinearMap.range (record A w T j))
    (motive := fun p => shift i p ∈ space A w T) h ?_ ?_ ?_
  · rintro j _ ⟨q,rfl⟩
    rw [shift_record]
    exact (space A w T).sum_mem fun _ _ => Submodule.smul_mem _ _ (recorded _ _ _ _ _)
  · exact (space A w T).zero_mem
  · intro p q hp hq
    rw [map_add]; exact Submodule.add_mem _ hp hq

theorem satisfies {x} (h : x ∈ space A w T) :
    tested T (fun i => x (w i.1) i.2) = 0 := by
  refine Submodule.iSup_induction (fun j => LinearMap.range (record A w T j))
    (motive := fun p => tested T (fun i => p (w i.1) i.2) = 0) h ?_ ?_ ?_
  · rintro j _ ⟨q,rfl⟩
    funext z
    exact (obstruction_apply (value A ∘ w) T q.val j z).symm.trans
      (congrFun (LinearMap.mem_ker.mp q.property) (j,z))
  · exact map_zero _
  · intro p q hp hq
    exact (map_add (tested T) (fun i => p (w i.1) i.2)
      (fun i => q (w i.1) i.2)).trans (by rw [hp,hq,add_zero])

def transition (i : Fin 2) : space A w T →ₗ[K] space A w T :=
  (shift i).restrict (fun _ hx => invariant A w T i hx)

end Orbit.Words
