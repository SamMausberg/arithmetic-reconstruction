import Arithmetic.Foundations.Completion.Schur16
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Arithmetic by prescribed scalar products at rank two

Theorem 81.7 uses the Schur complement of the identity and a short chain
of dot products for each arithmetic operation. The intermediate scalars
are independent unknown entries. The equations in this file impose only
zeros and ones on the dot products. We prove equivalence for all inputs,
including zero inputs to the shifted gates. The two-element field has
a separate colouring argument.
-/

namespace RankTwoGates

open Matrix
variable {K : Type} [Field K]

theorem pivot {M N : Type} [Fintype M] [Fintype N]
    (B : Matrix (Fin 2) N K) (C : Matrix M (Fin 2) K) (D : Matrix M N K) :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) B C D).rank ≤ 2 ↔ D = C * B := by
  have hs (X : Matrix M N K) := Schur16.rank_schur 1 1 B C X (one_mul _) (one_mul _)
  have he : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) B C (C * B)).rank = 2 := by
    simp [hs, Matrix.rank_zero]
  constructor
  · intro h
    apply Schur16.corner_unique 1 B C
    · rw [Matrix.rank_one, Fintype.card_fin]
      have := hs D
      rw [Fintype.card_fin] at this
      omega
    · rw [Matrix.rank_one, Fintype.card_fin, he]
  · rintro rfl
    exact he.le

/-- The successive rows and columns are (1,l), (1,p), (q,1), (w,0)
and (u,v). The last row also tests the second input (b,1). -/
def chain (a b u v : K) : Prop :=
  ∃ l p q w : K, a + l = 0 ∧ 1 + l*p = 0 ∧ q + p = 0 ∧
    q*w = 1 ∧ u*w = 1 ∧ u*b + v = 0

theorem chain_iff (a b u v : K) :
    chain a b u v ↔ a ≠ 0 ∧ u = -(1/a) ∧ v = b/a := by
  constructor
  · rintro ⟨l,p,q,w,hl,hp,hq,hw,hu,hv⟩
    have ha : a * p = 1 := by linear_combination p * hl - hp
    have hn := left_ne_zero_of_mul_eq_one ha
    have hp' : p = 1/a := (eq_div_iff hn).mpr ((mul_comm p a).trans ha)
    have hu' : u = q := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hw) (hu.trans hw.symm)
    have he : u = -(1/a) := by rw [hu', ← hp']; exact eq_neg_of_add_eq_zero_left hq
    refine ⟨hn, he, ?_⟩
    rw [he] at hv
    field_simp at hv ⊢
    linear_combination hv
  · rintro ⟨hn,rfl,rfl⟩
    refine ⟨-a,1/a,-(1/a),-a,?_,?_,?_,?_,?_,?_⟩ <;> field_simp
    all_goals ring

def subtract (a b z : K) : Prop := ∃ u v, chain a b u v ∧ u*z + v = 1

def quotient (a b z : K) : Prop :=
  ∃ u v p q, chain a b u v ∧ v*p = 1 ∧ q*p = 1 ∧ z + q = 0

theorem subtract_iff (a b z : K) : subtract a b z ↔ a ≠ 0 ∧ z = b - a := by
  simp only [subtract, chain_iff]
  constructor
  · rintro ⟨u,v,⟨ha,rfl,rfl⟩,h⟩
    field_simp at h
    exact ⟨ha, by linear_combination -h⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨_,_,⟨ha,rfl,rfl⟩, by field_simp; ring⟩

theorem quotient_iff (a b z : K) : quotient a b z ↔ a ≠ 0 ∧ b ≠ 0 ∧ z = -(b/a) := by
  simp only [quotient, chain_iff]
  constructor
  · rintro ⟨u,v,p,q,⟨ha,rfl,rfl⟩,hp,hq,hz⟩
    have hb : b ≠ 0 := by
      intro h
      rw [h, zero_div, zero_mul] at hp
      exact zero_ne_one hp
    have he := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hq) (hq.trans hp.symm)
    exact ⟨ha,hb, (eq_neg_of_add_eq_zero_left hz).trans (congrArg Neg.neg he)⟩
  · rintro ⟨ha,hb,rfl⟩
    refine ⟨_,_,a/b,b/a,⟨ha,rfl,rfl⟩,?_,?_,?_⟩ <;> field_simp
    all_goals ring

def plus (a b z : K) := ∃ t, subtract a 0 t ∧ subtract t b z
def times (a b z : K) := ∃ t, quotient a 1 t ∧ quotient t b z

theorem plus_iff (a b z : K) : plus a b z ↔ a ≠ 0 ∧ z = a + b := by
  simp [plus, subtract_iff, add_comm, sub_neg_eq_add, and_assoc]

theorem times_iff (a b z : K) : times a b z ↔ a ≠ 0 ∧ b ≠ 0 ∧ z = a * b := by
  simp [times, quotient_iff, div_neg, mul_comm, and_assoc]

/-- Choose an increment avoiding the two forbidden values. -/
private theorem shift (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (x : K) :
    ∃ c : K, c ≠ 0 ∧ c + x ≠ 0 := by
  obtain ⟨t, ht, ht'⟩ := h
  by_cases he : 1 + x = 0
  · exact ⟨t, ht, fun hx => ht' (add_right_cancel (hx.trans he.symm))⟩
  · exact ⟨1, one_ne_zero, he⟩

def sumGate (x y z : K) : Prop :=
  ∃ c X u, plus c x X ∧ plus X y u ∧ subtract c u z

def productGate (x y z : K) : Prop :=
  ∃ c d X Y p q r s a b,
    plus c x X ∧ plus d y Y ∧
    times X Y p ∧ times X d q ∧ times c Y r ∧ times c d s ∧
    subtract q p a ∧ subtract r a b ∧ plus s b z

theorem sumGate_iff (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (x y z : K) :
    sumGate x y z ↔ z = x + y := by
  simp only [sumGate, plus_iff, subtract_iff]
  constructor
  · rintro ⟨c, X, u, ⟨_,rfl⟩, ⟨_,rfl⟩, _, rfl⟩
    ring
  · rintro rfl
    obtain ⟨c, hc, hx⟩ := shift h x
    exact ⟨c, _, _, ⟨hc,rfl⟩, ⟨hx,rfl⟩, hc, by ring⟩

theorem productGate_iff (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (x y z : K) :
    productGate x y z ↔ z = x * y := by
  simp only [productGate, plus_iff, times_iff, subtract_iff]
  constructor
  · rintro ⟨c, d, X, Y, p, q, r, s, a, b, ⟨_,rfl⟩, ⟨_,rfl⟩, ⟨_,_,rfl⟩, ⟨_,_,rfl⟩,
      ⟨_,_,rfl⟩, ⟨_,_,rfl⟩, ⟨_,rfl⟩, ⟨_,rfl⟩, _, rfl⟩
    ring
  · rintro rfl
    obtain ⟨c, hc, hx⟩ := shift h x
    obtain ⟨d, hd, hy⟩ := shift h y
    exact ⟨c,d,_,_,_,_,_,_,_,_,⟨hc,rfl⟩,⟨hd,rfl⟩,⟨hx,hy,rfl⟩,⟨hx,hd,rfl⟩,
      ⟨hc,hy,rfl⟩,⟨hc,hd,rfl⟩,⟨mul_ne_zero hx hd,rfl⟩,⟨mul_ne_zero hc hy,rfl⟩,
      mul_ne_zero hc hd, by ring⟩

/-- A circuit can share input and output wires. Auxiliary variables inside
each gate are fresh, so no acyclicity hypothesis is needed for the equivalence. -/
inductive Gate (ι : Type) where
  | add (x y z : ι)
  | mul (x y z : ι)

variable {ι : Type}

def equation (v : ι → K) : Gate ι → Prop
  | .add x y z => v z = v x + v y
  | .mul x y z => v z = v x * v y

def products (v : ι → K) : Gate ι → Prop
  | .add x y z => sumGate (v x) (v y) (v z)
  | .mul x y z => productGate (v x) (v y) (v z)

theorem system_iff (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1)
    (constraints : Set (Gate ι)) (pin : ι → K → Prop) :
    (∃ v : ι → K, (∀ i, pin i (v i)) ∧ ∀ g ∈ constraints, products v g) ↔
    (∃ v : ι → K, (∀ i, pin i (v i)) ∧ ∀ g ∈ constraints, equation v g) := by
  have he (v : ι → K) : products v = equation v := by
    funext g
    apply propext
    cases g with
    | add => exact sumGate_iff h _ _ _
    | mul => exact productGate_iff h _ _ _
  simp only [he]

namespace Binary

abbrev V := ZMod 2 × ZMod 2

def dot (u v : V) := u.1 * v.1 + u.2 * v.2
def cross (u : V) : V := (u.2, u.1)

theorem three_colours : Fintype.card {v : V // v ≠ 0} = 3 := by
  rw [Fintype.card_subtype_compl (fun v : V => v = 0)]
  simp [V, ZMod.card]

theorem table : (∀ u : V, dot u (cross u) = 0) ∧
    ∀ a b : V, a ≠ 0 → b ≠ 0 → a ≠ b → dot a (cross b) = 1 := by decide

/-- After removing isolated vertices there are exactly three possible
nonzero row vectors. A choice of rows is a colouring iff suitable
columns satisfy all prescribed products. -/
theorem colour_iff (E : ι → ι → Prop) (active : ∀ i, ∃ j, E i j) :
    (∃ u v : ι → V, (∀ i, dot (u i) (v i) = 0) ∧
       ∀ i j, E i j → dot (u i) (v j) = 1) ↔
    ∃ f : ι → {v : V // v ≠ 0}, ∀ i j, E i j → f i ≠ f j := by
  constructor
  · rintro ⟨u,v,h0,h1⟩
    have hn (i : ι) : u i ≠ 0 := by
      obtain ⟨j,hj⟩ := active i
      intro hz
      have hi := h1 i j hj
      simp [hz,dot] at hi
    refine ⟨fun i => ⟨u i,hn i⟩, ?_⟩
    intro i j hij he
    have hu : u i = u j := congrArg Subtype.val he
    have hi := h1 i j hij
    rw [hu,h0] at hi
    exact zero_ne_one hi
  · rintro ⟨f,hf⟩
    exact ⟨fun i => (f i).val, fun i => cross (f i).val, fun _ => table.1 _,
      fun i j h => table.2 _ _ (f i).property (f j).property
        (fun e => hf i j h (Subtype.ext e))⟩

end Binary
end RankTwoGates
