import Arithmetic.Rank.Expansion.RankExpanderGap
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
Doubling a representation preserves the Hilbert--Schmidt gap exactly.
No assumption on the multiplicities of irreducible summands is needed.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

abbrev Double (V : Type*) := WithLp 2 (V × V)

def twice (T : End ℂ V) : End ℂ (Double V) := T.prodMap T
def doubled (U : ι → End ℂ V) : ι → End ℂ (Double V) := fun i => twice (U i)

omit [FiniteDimensional ℂ V] in
lemma twice_unitary {T : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖) (x : Double V) :
    ‖twice T x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) (ht x.fst)) (congrArg (· ^ 2) (ht x.snd))

lemma twice_adj (T : End ℂ V) : (twice T).adjoint = twice T.adjoint := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (LinearMap.adjoint_inner_left T y.fst x.fst)
    (LinearMap.adjoint_inner_left T y.snd x.snd)

def block (A B C D : End ℂ V) : End ℂ (Double V) := (A.coprod B).prod (C.coprod D)
def ul (T : End ℂ (Double V)) : End ℂ V :=
  ((LinearMap.fst ℂ V V).comp T).comp (LinearMap.inl ℂ V V)
def ur (T : End ℂ (Double V)) : End ℂ V :=
  ((LinearMap.fst ℂ V V).comp T).comp (LinearMap.inr ℂ V V)
def ll (T : End ℂ (Double V)) : End ℂ V :=
  ((LinearMap.snd ℂ V V).comp T).comp (LinearMap.inl ℂ V V)
def lr (T : End ℂ (Double V)) : End ℂ V :=
  ((LinearMap.snd ℂ V V).comp T).comp (LinearMap.inr ℂ V V)

omit [FiniteDimensional ℂ V] in
lemma block_repr (T : End ℂ (Double V)) : T = block (ul T) (ur T) (ll T) (lr T) := by
  apply LinearMap.ext
  intro x
  have he : x = WithLp.toLp 2 (x.fst,0) + WithLp.toLp 2 (0,x.snd) := by
    change (x.fst,x.snd) = (x.fst,(0:V)) + (0,x.snd)
    simp
  conv_lhs => rw [he,map_add]
  rfl

omit [FiniteDimensional ℂ V] in
lemma block_left (A B C D T : End ℂ V) :
    twice T * block A B C D = block (T*A) (T*B) (T*C) (T*D) := by
  apply LinearMap.ext
  intro x
  change (T (A x.fst + B x.snd),T (C x.fst + D x.snd)) =
    (T (A x.fst) + T (B x.snd),T (C x.fst) + T (D x.snd))
  rw [map_add,map_add]

omit [FiniteDimensional ℂ V] in
lemma block_right (A B C D T : End ℂ V) :
    block A B C D * twice T = block (A*T) (B*T) (C*T) (D*T) := rfl

omit [FiniteDimensional ℂ V] in
lemma block_sub (A B C D E F G H : End ℂ V) :
    block A B C D - block E F G H = block (A-E) (B-F) (C-G) (D-H) := by
  apply LinearMap.ext
  intro x
  change (A x.fst + B x.snd - (E x.fst + F x.snd),
      C x.fst + D x.snd - (G x.fst + H x.snd)) =
    (A x.fst - E x.fst + (B x.snd - F x.snd),C x.fst - G x.fst + (D x.snd - H x.snd))
  rw [add_sub_add_comm,add_sub_add_comm (C _) (D _)]

lemma hs2_orthobasis {J : Type*} [Fintype J] (T : End ℂ V) (b : OrthonormalBasis J ℂ V) :
    hs2 T = ∑ i, ‖T (b i)‖ ^ 2 := by
  rw [hs2,tr,LinearMap.trace_eq_sum_inner _ b,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Module.End.mul_apply,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma hs2_block (A B C D : End ℂ V) :
    hs2 (block A B C D) = hs2 A + hs2 B + hs2 C + hs2 D := by
  let b := stdOrthonormalBasis ℂ V
  rw [hs2_orthobasis _ (b.prod b),hs2_orthobasis A b,hs2_orthobasis B b,
    hs2_orthobasis C b,hs2_orthobasis D b,Fintype.sum_sum_type]
  have h1 : ∀ i, ‖block A B C D (b.prod b (.inl i))‖ ^ 2 =
      ‖A (b i)‖ ^ 2 + ‖C (b i)‖ ^ 2 := by
    intro i
    rw [OrthonormalBasis.prod_apply,WithLp.prod_norm_sq_eq_of_L2]
    change ‖A (b i) + B 0‖ ^ 2 + ‖C (b i) + D 0‖ ^ 2 = _
    simp
  have h2 : ∀ i, ‖block A B C D (b.prod b (.inr i))‖ ^ 2 =
      ‖B (b i)‖ ^ 2 + ‖D (b i)‖ ^ 2 := by
    intro i
    rw [OrthonormalBasis.prod_apply,WithLp.prod_norm_sq_eq_of_L2]
    change ‖A 0 + B (b i)‖ ^ 2 + ‖C 0 + D (b i)‖ ^ 2 = _
    simp
  simp only [h1,h2,sum_add_distrib]
  ring

lemma energy_block [Fintype ι] (U : ι → End ℂ V) (A B C D : End ℂ V) :
    energy (doubled U) (block A B C D) = energy U A + energy U B + energy U C + energy U D := by
  simp only [energy,doubled,block_left,block_right,block_sub,hs2_block,sum_add_distrib]

lemma Gap.double [Fintype ι] {κ : ℝ} (h : Gap U κ) : Gap (doubled U) κ := by
  intro T
  obtain ⟨A,ha,hA⟩ := h (ul T)
  obtain ⟨B,hb,hB⟩ := h (ur T)
  obtain ⟨C,hc,hC⟩ := h (ll T)
  obtain ⟨D,hd,hD⟩ := h (lr T)
  refine ⟨block A B C D,?_,?_⟩
  · intro i
    change block A B C D * twice (U i) = twice (U i) * block A B C D
    rw [block_right,block_left,(ha i).eq,(hb i).eq,(hc i).eq,(hd i).eq]
  · rw [block_repr T,block_sub,hs2_block,energy_block]
    linarith only [hA,hB,hC,hD]

end RankExpander
