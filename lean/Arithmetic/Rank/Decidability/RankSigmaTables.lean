import Arithmetic.Rank.Decidability.RankSigmaCoefficients
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Rectangular matrices coded as lists of rows. All operations are total on
ragged inputs, with missing entries read as zero.
-/
namespace RankUniversal

abbrev Table := List (List Coeff.Scalar)

def seq {α : Type*} (n : ℕ) (f : ℕ → α) := (List.range n).map f

theorem seq_get {α : Type*} {n i : ℕ} (h : i < n) (f : ℕ → α) (d : α) :
    (seq n f).getD i d = f i := by
  unfold seq
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,
    List.getElem_range]

theorem seq_prim {α β : Type*} [Primcodable α] [Primcodable β] {n : α → ℕ} {f : α → ℕ → β}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun x => seq (n x) (f x)) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf

theorem bounded_prim {α : Type*} [Primcodable α] {n : α → ℕ} {P : α → ℕ → Prop}
    (hn : Primrec n) (hp : PrimrecRel P) : PrimrecPred (fun a => ∀ i < n a, P a i) := by
  obtain ⟨d,hd⟩ := hp
  let f : α → ℕ → Bool := fun a i => @decide _ (d (a,i))
  let g : α → ℕ × Bool → Bool := fun a z => z.2 && f a z.1
  have hf : Primrec₂ f := hd
  have hg : Primrec₂ g := Primrec₂.mk (Primrec.and.comp (Primrec.snd.comp Primrec.snd)
    (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
  have hh := Primrec.nat_rec' hn (Primrec.const true) hg
  apply (Primrec.eq.comp hh (Primrec.const true)).of_eq
  intro a
  have he (j : ℕ) :
      Nat.rec true (fun i b => g a (i,b)) j = true ↔ ∀ i < j, P a i := by
    induction j with
    | zero => simp
    | succ j ih =>
      change (_ && f a j) = true ↔ _
      rw [Bool.and_eq_true,ih]
      have hs : f a j = true ↔ P a j := @decide_eq_true_eq _ (d (a,j)) |>.to_iff
      rw [hs]
      exact Nat.forall_lt_succ_right.symm
  exact he _

namespace Table
open Coeff

def entry (A : Table) (i j : ℕ) : Scalar :=
  ((A.getD i []).getD j (num 0))

def tab (m n : ℕ) (f : ℕ → ℕ → Scalar) : Table :=
  seq m (fun i => seq n (f i))

theorem entry_tab (m n : ℕ) (f : ℕ → ℕ → Scalar) (i : Fin m) (j : Fin n) :
    entry (tab m n f) i j = f i j := by
  rw [entry,tab,seq_get i.isLt,seq_get j.isLt]

def sum (p n : ℕ) (f : ℕ → Scalar) : Scalar :=
  Nat.rec (num 0) (fun i s => add p s (f i)) n

def nat (n a : ℕ) := tab n n fun i j => num (if i = j then a else 0)
def minus (n : ℕ) (A : Table) := tab n n fun i j => opp (entry A i j)
def plus (p n : ℕ) (A B : Table) :=
  tab n n fun i j => add p (entry A i j) (entry B i j)
def product (p n r : ℕ) (A B : Table) :=
  tab n n fun i j => sum p r fun l => mul p (entry A i l) (entry B l j)

def same (p n : ℕ) (A B : Table) :=
  ∀ i < n, ∀ j < n, equal p (entry A i j) (entry B i j)

noncomputable section
variable (K : Type*) [Field K]
local notation "p" => ringChar K

def readMat (m n : ℕ) (A : Table) : Matrix (Fin m) (Fin n) (prime K) :=
  Matrix.of fun i j => read K (entry A i j)

theorem onto (m n : ℕ) : Function.Surjective (readMat K m n) := by
  intro A
  choose f hf using fun (i : Fin m) (j : Fin n) => Coeff.onto K (A i j)
  let g (i j : ℕ) := if h : i < m then
    if h' : j < n then f ⟨i,h⟩ ⟨j,h'⟩ else num 0 else num 0
  refine ⟨tab m n g,?_⟩
  ext i j
  rw [readMat,Matrix.of_apply,entry_tab]
  simp [g,i.isLt,j.isLt,hf]

theorem read_sum (n : ℕ) (f : ℕ → Scalar) :
    read K (sum p n f) = ∑ i ∈ Finset.range n, read K (f i) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    change read K (add p (sum p n f) (f n)) = _
    rw [read_add,ih,Finset.sum_range_succ]

@[simp] theorem read_nat (n a : ℕ) : readMat K n n (nat n a) = a := by
  ext i j
  rw [readMat,Matrix.of_apply,nat,entry_tab,read_num,Matrix.natCast_apply]
  simp [Fin.val_inj]

@[simp] theorem read_minus (n : ℕ) (A : Table) :
    readMat K n n (minus n A) = -readMat K n n A := by
  ext i j
  simp only [readMat,Matrix.of_apply,minus,entry_tab,read_opp,Matrix.neg_apply]

@[simp] theorem read_plus (n : ℕ) (A B : Table) :
    readMat K n n (plus p n A B) = readMat K n n A + readMat K n n B := by
  ext i j
  simp only [readMat,Matrix.of_apply,plus,entry_tab,read_add,Matrix.add_apply]

@[simp] theorem read_product (n r : ℕ) (A B : Table) :
    readMat K n n (product p n r A B) = readMat K n r A * readMat K r n B := by
  apply Matrix.ext
  intro i j
  simp only [readMat,Matrix.of_apply,product,entry_tab,read_sum,read_mul,Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range (fun l => read K (entry A i l)*read K (entry B l j)) r).symm

theorem same_iff (n : ℕ) (A B : Table) :
    same p n A B ↔ readMat K n n A = readMat K n n B := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    exact (read_equal K _ _).mp (h _ i.isLt _ j.isLt)
  · intro h i hi j hj
    apply (read_equal K _ _).mpr
    exact congrArg (fun M => M ⟨i,hi⟩ ⟨j,hj⟩) h

end
end Table
end RankUniversal
