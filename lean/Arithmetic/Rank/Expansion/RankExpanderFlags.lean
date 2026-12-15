import Arithmetic.Rank.Expansion.RankExpanderGreedy
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Invariant singular flags and pivot bounds. A stable space is invariant
under the tuple and the adjoint tuple, so the argument applies to any
finite-dimensional tuple, including reducible unitary representations.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n r : ℕ}

def Stable (U : ι → End ℂ V) (X : Submodule ℂ V) : Prop :=
  ∀ a x, x ∈ X → U a x ∈ X ∧ (U a).adjoint x ∈ X

def Aligned (U : ι → End ℂ V) (b : Fin n → V) (i : Fin n) : Prop :=
  ∀ a j k, j < i → i ≤ k → ⟪b j, U a (b k)⟫_ℂ = 0 ∧ ⟪b j, (U a).adjoint (b k)⟫_ℂ = 0

def defect (X Y : Submodule ℂ V) : ℝ :=
  2 * (finrank ℂ (X ⊓ Y : Submodule ℂ V) : ℝ) - (finrank ℂ Y : ℝ)

def forms (b : Fin n → V) := fun i => innerₛₗ ℂ (b i)

def rowMat (X : Submodule ℂ V) (b : Fin n → V) (q : Fin r → X) (f : Fin r → Fin n) :
    Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b (f i), (q j : V)⟫_ℂ

lemma expand {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b)
    (x : V) : ∑ i, ⟪b i, x⟫_ℂ • b i = x := by
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin,hn]
  simpa only [OrthonormalBasis.coe_mk] using (OrthonormalBasis.mk hb ht).sum_repr' x

lemma separate {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b)
    (x : V) (hx : ∀ i, forms b i x = 0) : x = 0 := by
  rw [← expand hn hb x]
  apply sum_eq_zero
  intro i _
  change forms b i x • b i = 0
  rw [hx i,zero_smul]

lemma map_flag {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b)
    {i : Fin n} {T : End ℂ V} (h : ∀ j k, j < i → i ≤ k → ⟪b j, T (b k)⟫_ℂ = 0)
    {x : V} (hx : x ∈ flag (forms b) i.val) : T x ∈ flag (forms b) i.val := by
  intro j hj
  change ⟪b j,T x⟫_ℂ = 0
  rw [← expand hn hb x,map_sum,inner_sum]
  apply sum_eq_zero
  intro k _
  rw [map_smul,inner_smul_right]
  rcases lt_or_ge k i with hk|hk
  · change forms b k x * _ = 0
    rw [mem_flag.mp hx k hk,zero_mul]
  · rw [h j k hj hk,mul_zero]

lemma Stable.of_aligned {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b)
    {U : ι → End ℂ V} {i : Fin n} (hi : Aligned U b i) :
    Stable U (flag (forms b) i.val) := by
  intro a x hx
  exact ⟨map_flag hn hb (fun j k hj hk => (hi a j k hj hk).1) hx,
    map_flag hn hb (fun j k hj hk => (hi a j k hj hk).2) hx⟩

lemma flag_dim {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b) (i : Fin n) :
    finrank ℂ (flag (forms b) i.val) ≤ (univ.filter (fun j => i ≤ j)).card := by
  rw [← pivots_tail (separate hn hb) i.val i.isLt.le]
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩

lemma flag_intersection (X : Submodule ℂ V) (b : Fin n → V) (i : Fin n) :
    finrank ℂ (flag (fun j => (forms b j).comp X.subtype) i.val) ≤
    finrank ℂ (X ⊓ flag (forms b) i.val : Submodule ℂ V) := by
  let Y := flag (fun j => (forms b j).comp X.subtype) i.val
  let L : Y →ₗ[ℂ] (X ⊓ flag (forms b) i.val : Submodule ℂ V) :=
    (X.subtype.comp Y.subtype).codRestrict _ (fun x => ⟨x.val.property,x.property⟩)
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun x y h => Subtype.ext (Subtype.ext (congrArg
      (fun z : (X ⊓ flag (forms b) i.val : Submodule ℂ V) => (z : V)) h)))

omit [FiniteDimensional ℂ V] in
lemma rowMat_nonzero {X : Submodule ℂ V} {b : Fin n → V} {q : Fin r → X}
    (hq : Orthonormal ℂ q) {f : Fin r → Fin n}
    (h : ∀ x : X, (∀ j, forms b (f j) x = 0) → x = 0) :
    (rowMat X b q f).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hs : ∑ j, v j • q j = 0 := by
    apply h
    intro i
    have hi := congrFun h0 i
    simpa only [Matrix.mulVec,dotProduct,rowMat,Matrix.of_apply,Pi.zero_apply,
      forms,innerₛₗ_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      inner_sum,inner_smul_right,mul_comm] using hi
  exact hv (funext (Fintype.linearIndependent_iff.mp hq.linearIndependent v hs))

def Captures (U : ι → End ℂ V) (D : ℝ) (b : Fin n → V) (f : Fin r → Fin n) : Prop :=
  ∀ i, Aligned U b i →
      2 * ((univ.filter (fun j => i ≤ f j)).card : ℝ) ≤
        ((univ.filter (fun j => i ≤ j)).card : ℝ) + D

lemma pointwise_minor {U : ι → End ℂ V} {D : ℝ} {X : Submodule ℂ V}
    (hd : ∀ Y, Stable U Y → defect X Y ≤ D)
    (hn : finrank ℂ V = n) (hr : finrank ℂ X = r)
    {b : Fin n → V} {q : Fin r → X} (hb : Orthonormal ℂ b) (hq : Orthonormal ℂ q) :
    ∃ f, Captures U D b f ∧ (rowMat X b q f).det ≠ 0 := by
  have hs : ∀ x : X, (∀ i, ((forms b i).comp X.subtype) x = 0) → x = 0 :=
    fun x hx => Subtype.ext (separate hn hb x hx)
  obtain ⟨f,hf,hcount⟩ := greedy hs hr
  refine ⟨f,?_,rowMat_nonzero hq hf⟩
  intro i hi
  rw [hcount]
  have hu := hd _ (Stable.of_aligned hn hb hi)
  unfold defect at hu
  have ha := Nat.cast_le (α := ℝ) |>.mpr (flag_intersection X b i)
  have hc := Nat.cast_le (α := ℝ) |>.mpr (flag_dim hn hb i)
  linarith

end RankExpander
