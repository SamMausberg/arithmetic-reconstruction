import Arithmetic.Bases.Binary.RotaBinStripe

/-!
# Computing the mixed form one coordinate word at a time

For each admissible outer permutation h the three unmarked slots
contribute a product of polynomials over the binary field. A monomial
is a bit at its degree, so multiplying by one monomial uses a shift.
-/
open Finset
namespace Rota.Field5.Binary
open Expansion

set_option maxRecDepth 6000
set_option maxHeartbeats 180000

def options : ℕ → List Pair
  | 3 => [(0,1), (1,0)]
  | 5 => [(0,2), (2,0)]
  | 9 => [(0,3), (3,0)]
  | 17 => [(0,4), (4,0)]
  | 6 => [(1,2), (2,1)]
  | 10 => [(1,3), (3,1)]
  | 18 => [(1,4), (4,1)]
  | 12 => [(2,3), (3,2)]
  | 20 => [(2,4), (4,2)]
  | 24 => [(3,4), (4,3)]
  | _ => []

def opt (i j k : Idx) := options (31 - (weight i ||| weight j ||| weight k))

set_option maxHeartbeats 1500000 in
theorem opt_eq : ∀ i j k, opt i j k = rowChoices i j k := by decide +kernel

def degree (a : Pair) := 32 * weight a.1 + weight a.2

def missingDegree (a : Choices) :=
  degree (a 4) + degree (a 3) + degree (a 2) +
    (weight (a 0).2 + 32 * weight (a 1).1)

theorem pair_bit (a : Choices) (j l : Idx) :
    scalar (decide (missingDegree a = pos j l)) =
    (wordSign (Function.update (fstWord a) 0 j) : K) *
      (wordSign (Function.update (sndWord a) 1 l) : K) := by
  rw [sign_pair]
  have h : ∀ i, weight i ≤ 16 := by decide
  have hj := h j
  have hl := h l
  have he : missingDegree a = pos j l ↔
      32 * total (Function.update (fstWord a) 0 j) +
        total (Function.update (sndWord a) 1 l) = 1023 := by
    simp only [total, Function.update_apply, show (0 : Idx) ≠ 1 by decide,
      show (1 : Idx) ≠ 0 by decide,
      show (2 : Idx) ≠ 0 by decide, show (3 : Idx) ≠ 0 by decide, show (4 : Idx) ≠ 0 by decide,
      show (2 : Idx) ≠ 1 by decide, show (3 : Idx) ≠ 1 by decide, show (4 : Idx) ≠ 1 by decide,
      if_true, if_false, fstWord, sndWord, pos, missingDegree, degree]
    omega
  simp only [he]

def atomCode (a : Choices) := put (a 0).1 (a 1).2 (1 <<< missingDegree a)

theorem eval_atomCode {w h : Word} (hh : h ∈ admissible id w)
    {a : Choices} (ha : a ∈ assignments id w h) (A B : Mat K) :
    eval (atomCode a) A B = contribution id w h 0 1 a A B := by
  rw [atomCode,eval_put,contribution,co_one hh ha,one_mul,rowProj_det,rowProj_det]
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,pair_bit,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  rw [fstWord,sndWord]
  ring

def poly (w h : Word) :=
  let U (i : Idx) := opt i (w i) (h i)
  let p₄ := xorL (U 4) (fun a ↦ 1 <<< degree a)
  let p₃ := xorL (U 3) (fun a ↦ p₄ <<< degree a)
  let p₂ := xorL (U 2) (fun a ↦ p₃ <<< degree a)
  xorL (U 0) (fun b ↦ xorL (U 1) (fun c ↦
    put b.1 c.2 (p₂ <<< (weight b.2 + 32 * weight c.1))))

theorem put_xorL {α : Type*} (i j : Idx) (l : List α) (f : α → ℕ) :
    put i j (xorL l f) = xorL l (fun a ↦ put i j (f a)) := by
  rw [put,xorL_and,xorL_shift]
  rfl

theorem poly_eq (w h : Word) : poly w h = xorL (assignments id w h) atomCode := by
  have ht {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
      xorL (l.flatMap f) g = xorL l (fun a ↦ xorL (f a) g) := by
    have hap (l r : List β) : xorL (l ++ r) g = xorL l g ^^^ xorL r g := by
      induction l with
      | nil => simp [xorL]
      | cons a l ih => simp [xorL,ih,Nat.xor_assoc]
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,hap,xorL,ih]
  have hm {α β : Type} (l : List α) (f : α → β) (g : β → ℕ) :
      xorL (l.map f) g = xorL l (fun a ↦ g (f a)) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,xorL,xorL,ih]
  simp only [poly, assignments, tuples, opt_eq, id_eq, ht, hm, xorL_shift, put_xorL,
    ← Nat.shiftLeft_add]
  rfl

def code (w : Word) := xorL (admissible id w) (poly w)

theorem sumL_congr_mem {α : Type} {l : List α} {f g : α → K} (h : ∀ a ∈ l, f a = g a) :
    sumL l f = sumL l g := congrArg List.sum (List.map_congr_left h)

theorem eval_code (w : Word) (A B : Mat K) :
    eval (code w) A B = sumL (atoms id w 0 1) (Atom.value A B) := by
  rw [code,eval_xorL,atoms_sum,form]
  apply sumL_congr_mem
  intro h hh
  rw [poly_eq,eval_xorL]
  apply sumL_congr_mem
  exact fun a ha ↦ eval_atomCode hh ha A B

end Rota.Field5.Binary
