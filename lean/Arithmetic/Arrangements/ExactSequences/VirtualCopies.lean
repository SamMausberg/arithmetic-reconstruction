import Arithmetic.Arrangements.ExactSequences.VirtualSum

/-!
Multiplicity can be counted twice, once in the certificate and once
in the matrix size at which a polynomial system is solved.
-/
noncomputable section
namespace Virtual
open RankHom Module

variable {U V W Y D E T I : Type} {K : Type*} [Field K]

def coeff (R : Type*) [Zero R] [One R] (n : ℕ) (L : Support) :=
  fun (i : Fin 3) => Matrix.of (fun a b : Fin n =>
    if (i.val,a.val,b.val) ∈ L then (1:R) else 0)

theorem coeff_cast (K : Type*) [Field K] (n : ℕ) (L : Support) :
    coeff K n L = RankHom.cast K (decode n L) := by
  funext i
  ext a b
  exact (cast_decode K n L i a b).symm

def part (f : Matrix D ((U × I) × T) K) (v : I × T) : Matrix D U K :=
  f.submatrix id fun i => ((i,v.1),v.2)

def together (f : I × T → Matrix D U K) : Matrix D ((U × I) × T) K :=
  Matrix.of fun i j => f (j.1.2,j.2) i j.1.1

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  [Fintype D] [Fintype E] (n : ℕ) (L : Support)
  (X : Fin 3 → Matrix E D K)

omit [Fintype I] [Fintype T] in
theorem coeff_apply (t : Fin 3) (i j : Fin n) (a b : I) (c d : T) :
    flat (copies I (coeff (Block T K) n L)) t ((i,a),c) ((j,b),d) =
    if a = b then if c = d then coeff K n L t i j else 0 else 0 := by
  simp only [flat,unroll,Matrix.of_apply,copies,Matrix.blockDiagonal_apply,coeff]
  split_ifs <;> simp_all [Matrix.one_apply]

omit [Fintype E] in
theorem repeat_iff (p : Matrix D ((Fin n × I) × T) K × Matrix E ((Fin n × I) × T) K) :
    p ∈ Hom (flat (copies I (coeff (Block T K) n L))) X ↔
    ∀ v : I × T, (part p.1 v,part p.2 v) ∈ Hom (coeff K n L) X := by
  simp only [mem_hom]
  constructor
  · intro h v i
    ext a b
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,coeff_apply,part,mul_ite] using
      Matrix.ext_iff.mpr (h i) a ((b,v.1),v.2)
  · intro h i
    ext a b
    rcases b with ⟨⟨j,k⟩,t⟩
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,coeff_apply,part,mul_ite] using
      Matrix.ext_iff.mpr (h (k,t) i) a j

def repeat_equiv : Hom (flat (copies I (coeff (Block T K) n L))) X ≃ₗ[K]
    (I × T → Hom (coeff K n L) X) where
  toFun p v := ⟨_, (repeat_iff n L X p.val).mp p.property v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨(together fun v => (q v).val.1, together fun v => (q v).val.2),
    (repeat_iff n L X _).mpr fun v => (q v).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem repeat_dim : finrank K (Hom (flat (copies I (coeff (Block T K) n L))) X) =
    (Fintype.card I * Fintype.card T) * finrank K (Hom (coeff K n L) X) := by
  rw [(repeat_equiv n L X).finrank_eq, finrank_pi_fintype]
  simp [Fintype.card_prod]

end Virtual
