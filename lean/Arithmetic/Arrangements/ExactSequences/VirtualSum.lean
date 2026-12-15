import Arithmetic.Arrangements.ExactSequences.VirtualExact

/-! Dimension of a Hom space out of a sum, allowing coefficients in matrix rings. -/
noncomputable section
namespace Virtual
open RankHom Module

variable {ι U V W Y D E T : Type} {K : Type*} [Field K]

def plus {R : Type*} [Zero R] (A : ι → Matrix V U R) (C : ι → Matrix Y W R) :=
  fun i => Matrix.fromBlocks (A i) 0 0 (C i)

def copies {R : Type*} [Zero R] (T : Type) [DecidableEq T] (A : ι → Matrix V U R) :=
  fun i => Matrix.blockDiagonal (fun _ : T => A i)

abbrev Block (T : Type) (K : Type*) := Matrix T T K
def unroll (A : Matrix V U (Block T K)) : Matrix (V × T) (U × T) K :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

def flat (A : ι → Matrix V U (Block T K)) := fun i => unroll (A i)

def cut (g : U → V) (f : Matrix D (V × T) K) : Matrix D (U × T) K :=
  f.submatrix id fun i => (g i.1,i.2)

def glue (f : Matrix D (U × T) K) (g : Matrix D (W × T) K) : Matrix D ((U ⊕ W) × T) K :=
  Matrix.of fun i j => Sum.elim (fun a => f i (a,j.2)) (fun b => g i (b,j.2)) j.1

variable [Fintype U] [Fintype V] [Fintype W] [Fintype Y] [Fintype D] [Fintype E] [Fintype T]
variable (A : ι → Matrix V U (Block T K)) (C : ι → Matrix Y W (Block T K))
    (X : ι → Matrix E D K)

omit [Fintype U] [Fintype W] [Fintype E] in
theorem add_iff (p : Matrix D ((U ⊕ W) × T) K × Matrix E ((V ⊕ Y) × T) K) :
    p ∈ Hom (flat (plus A C)) X ↔
    (cut Sum.inl p.1,cut Sum.inl p.2) ∈ Hom (flat A) X ∧
    (cut Sum.inr p.1,cut Sum.inr p.2) ∈ Hom (flat C) X := by
  rw [mem_hom,mem_hom,mem_hom]
  constructor
  · intro h
    constructor
    · intro i
      ext y z
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, plus,
        cut, flat, unroll] using Matrix.ext_iff.mpr (h i) y (Sum.inl z.1,z.2)
    · intro i
      ext y z
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, plus,
        cut, flat, unroll] using Matrix.ext_iff.mpr (h i) y (Sum.inr z.1,z.2)
  · rintro ⟨h,g⟩ i
    ext y z
    rcases z with ⟨a|b,t⟩
    · simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, plus,
        cut, flat, unroll] using Matrix.ext_iff.mpr (h i) y (a,t)
    · simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, plus,
        cut, flat, unroll] using Matrix.ext_iff.mpr (g i) y (b,t)

def add_equiv : Hom (flat (plus A C)) X ≃ₗ[K] Hom (flat A) X × Hom (flat C) X where
  toFun p :=
    let h := (add_iff A C X p.val).mp p.property
    (⟨_,h.1⟩,⟨_,h.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨(glue q.1.val.1 q.2.val.1, glue q.1.val.2 q.2.val.2),
    (add_iff A C X _).mpr ⟨q.1.property, q.2.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext i j
      rcases j with ⟨a|b,t⟩ <;> rfl
    · ext i j
      rcases j with ⟨a|b,t⟩ <;> rfl
  right_inv q := rfl

theorem add_dim : finrank K (Hom (flat (plus A C)) X) =
    finrank K (Hom (flat A) X) + finrank K (Hom (flat C) X) := by
  rw [(add_equiv A C X).finrank_eq,finrank_prod]

end Virtual
