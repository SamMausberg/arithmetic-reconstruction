import Arithmetic.Rank.Comparisons.RankModRecovery

/-! A morphism out of a modular encoding is determined by its first column. -/
namespace RankMod
open RankLoop
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]
  (M : Pair D K) (X : Pair Y K) (p q r : Matrix Y D K)

omit [DecidableEq Y] in
theorem columns :
    line p q r ∈ Hom (encode M) X ↔
    (q = X 0*p ∧ r = X 0*q ∧ p = X 0*r) ∧
    (-p = X 1*p ∧ p*M 1 + q = X 1*q ∧ p*(1+M 0)+r = X 1*r) := by
  rw [mem_hom,show (∀ i, line p q r * encode M i = X i * line p q r) ↔
      line p q r * encode M 0 = X 0 * line p q r ∧
      line p q r * encode M 1 = X 1 * line p q r from
    ⟨fun h => ⟨h _,h _⟩,fun h i => by
      rcases show i=0 ∨ i=1 by omega with rfl|rfl; exact h.1; exact h.2⟩]
  simp [cycle,flip,line_mul,mul_line,line_inj]

def extend : Matrix Y (Triple D) K := line p (X 0*p) (X 0^2*p)

def first (M : Matrix Y (Triple D) K) : Matrix Y D K := M.submatrix id Sum.inl

theorem extend_iff :
    extend X p ∈ Hom (encode M) X ↔
    X 0 ^ 3 * p = p ∧ X 1 * p = -p ∧ p ∈ Hom M (unpack X) := by
  rw [extend,columns]
  have h0 : X 0 * (X 0 * p) = X 0 ^ 2 * p := by rw [pow_two,Matrix.mul_assoc]
  have h1 : X 0 * (X 0 ^ 2 * p) = X 0 ^ 3 * p := by rw [pow_succ' (X 0) 2,Matrix.mul_assoc]
  rw [h0,h1]
  have he (t : Matrix Y D K) (A : Matrix D D K) :
      p*A + t = X 1*t ↔ p*A = (X 1 - 1)*t := by
    rw [Matrix.sub_mul,Matrix.one_mul,eq_sub_iff_add_eq]
  have hf : p * (1+M 0) = (X 1 - 1) * (X 0 ^ 2 * p) ↔
      p*M 0 = unpack X 0 * p := by
    rw [Matrix.mul_add,Matrix.mul_one,add_comm,unpack_zero,lead,Matrix.sub_mul ((X 1-1)*X 0^2) 1,
      Matrix.one_mul,eq_sub_iff_add_eq,Matrix.mul_assoc]
  rw [he,he,hf,←Matrix.mul_assoc (X 1 - 1)]
  have hu : (X 1-1) * X 0 = unpack X 1 := rfl
  rw [hu,mem_hom]
  constructor
  · rintro ⟨⟨_,_,h⟩,g,j,k⟩
    refine ⟨h.symm,g.symm,?_⟩
    intro i
    rcases show i=0 ∨ i=1 by omega with rfl|rfl; exact k; exact j
  · rintro ⟨h,g,j⟩
    exact ⟨⟨rfl,rfl,h.symm⟩,g.symm,j _,j _⟩

theorem extend_first {M : Pair D K} {X : Pair Y K} {F : Matrix Y (Triple D) K}
    (h : F ∈ Hom (encode M) X) : extend X (first F) = F := by
  let q := F.submatrix id (fun i => Sum.inr (Sum.inl i))
  let r := F.submatrix id (fun i => Sum.inr (Sum.inr i))
  have hf : line (first F) q r = F := by ext i (j|j|j) <;> rfl
  have he := (columns M X (first F) q r).mp (by rw [hf]; exact h)
  rw [extend,pow_two,Matrix.mul_assoc,←he.1.1,←he.1.2.1,hf]

theorem first_mem (F : Hom (encode M) X) :
    X 0 ^ 3 * first F.val = first F.val ∧ X 1 * first F.val = -first F.val ∧
      first F.val ∈ Hom M (unpack X) :=
  (extend_iff M X _).mp (by rw [extend_first F.property]; exact F.property)

end RankMod
