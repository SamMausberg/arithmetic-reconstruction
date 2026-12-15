import Arithmetic.Arrangements.Orbits.CommuteBasic

/-! A target for the triple built from any two endomorphisms. -/
noncomputable section
namespace Orbit.Radical
open RankLoop
open scoped Matrix
variable {Y K : Type} [Field K] [Fintype Y]
  (X : Pair Y K)

abbrev Three (Y K : Type) := Fin 3 → Y → K
def nodes : Submodule K (Y → K) := ⨅ i, LinearMap.ker (X i).mulVecLin

theorem nodes_iff (v : Y → K) : v ∈ nodes X ↔ ∀ i, X i *ᵥ v = 0 := by
  simp only [nodes,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

def Valid (p q : Three Y K) : Prop :=
  (∀ i : Fin 2, X i *ᵥ p 0 = p i.succ) ∧
  (∀ i j : Fin 2, X i *ᵥ p j.succ = q (ix i j))

def sources : Submodule K (Three Y K × Three Y K) where
  carrier := {x | Valid X x.1 x.2 ∧ ∀ i, x.2 i ∈ nodes X}
  zero_mem' := by simp [Valid]
  add_mem' := by
    intro a b p q
    refine ⟨⟨fun i => ?_,fun i j => ?_⟩,fun i => Submodule.add_mem _ (p.2 i) (q.2 i)⟩
    · simp [Matrix.mulVec_add,p.1.1 i,q.1.1 i]
    · simp [Matrix.mulVec_add,p.1.2 i j,q.1.2 i j]
  smul_mem' := by
    intro a b p
    refine ⟨⟨fun i => ?_,fun i j => ?_⟩,fun i => Submodule.smul_mem _ a (p.2 i)⟩
    · simp [Matrix.mulVec_smul,p.1.1 i]
    · simp [Matrix.mulVec_smul,p.1.2 i j]

def probe (i : Fin 3) : sources X →ₗ[K] nodes X where
  toFun x := ⟨x.val.2 i,x.property.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {U V : Type} [Fintype V]
  (A : Fin 3 → Matrix V U K)

def weight (q : V → Y → K) (u : U) : Three Y K :=
  fun i => ∑ v, A i v u • q v

def cols (L : Matrix Y (Layer U V) K) (u : U) : Three Y K := fun j y => L y (.inl (j,u))
def rows (L : Matrix Y (Layer U V) K) (v : V) : Y → K := fun y => L y (.inr v)

omit [Fintype Y] in
theorem weighted (L : Matrix Y (Layer U V) K) (u : U) (i : Fin 3) (y : Y) :
    weight A (rows L) u i y = ∑ v, L y (.inr v) * A i v u := by
  simp [weight,Finset.sum_apply,rows,mul_comm]

variable [Fintype U] [DecidableEq U]

theorem intertwine (L : Matrix Y (Layer U V) K) :
    L ∈ Hom (encode A) X ↔
    (∀ u, Valid X (cols L u) (weight A (rows L) u)) ∧ (∀ v, rows L v ∈ nodes X) := by
  rw [RankLoop.mem_hom]
  have h₁ (i : Fin 2) (j : Fin 3) (u : U) (y : Y) :
      (X i * L) y (.inl (j,u)) = (X i *ᵥ cols L u j) y := rfl
  have h₂ (i : Fin 2) (v : V) (y : Y) :
      (X i * L) y (.inr v) = (X i *ᵥ rows L v) y := rfl
  constructor
  · intro h
    refine ⟨fun u => ⟨fun i => ?_,fun i j => ?_⟩,fun v => (nodes_iff X _).mpr (fun i => ?_)⟩
    · funext y
      rw [← h₁,← h,head]; rfl
    · funext y
      rw [← h₁,← h,tail,weighted]
    · funext y
      rw [← h₂,← h,foot]; rfl
  · rintro ⟨h,k⟩ i
    ext y (⟨j,u⟩|v)
    · refine Fin.cases ?_ (fun t => ?_) j
      · rw [h₁,head,(h u).1 i]; rfl
      · rw [h₁,tail,(h u).2 i t,weighted]
    · rw [h₂,foot,(nodes_iff X _).mp (k v) i]; rfl

end Orbit.Radical
