import Arithmetic.Arrangements.ExactSequences.VirtualTerm

/-! Primitive recursive families of block sums, direct powers and binary coefficients. -/
noncomputable section
namespace Virtual.Syntax
open NCPoly Primrec RankUniversal RankUniversal.Postfix RankHom

def order : Shape := Shape.dim (fun x => x.1.1) (fst.comp fst)

namespace Term
variable {I J L M : Shape} {R : Type*} [Ring R]

def coefficient (s : Input → Support) (hs : Primrec s) (a : Fin 3) : Term order order where
  cell x := coeff (Expr ℕ) x.1.1 (s x) a
  witness := by
    refine ⟨fun z => if (a.val,z.2) ∈ s z.1 then [(1,1)] else [(1,0)],?_,?_⟩
    · exact Primrec.ite (Graphs.membership_prim (hs.comp fst) ((const _).pair snd))
        (const _) (const _)
    · intro x i j
      change (if (a.val,i.val,j.val) ∈ s x then [(1,1)] else [(1,0)]) =
        serialize _root_.id (if (a.val,i.val,j.val) ∈ s x then (1:Expr ℕ) else 0)
      split_ifs <;> rfl

def diag (A : Term I J) (B : Term L M) : Term (I.sum L) (J.sum M) where
  cell x := Matrix.fromBlocks (A.cell x) 0 0 (B.cell x)
  witness := by
    obtain ⟨f,hf,ef⟩ := A.witness
    obtain ⟨g,hg,eg⟩ := B.witness
    let p (z : Loc) := (Nat.unpair z.2.1).1
    let q (z : Loc) := (Nat.unpair z.2.2).1
    let r (z : Loc) := (z.1,(Nat.unpair z.2.1).2,(Nat.unpair z.2.2).2)
    have hp : Primrec p := fst.comp (unpair.comp (fst.comp snd))
    have hq : Primrec q := fst.comp (unpair.comp (snd.comp snd))
    have hr : Primrec r := fst.pair ((snd.comp (unpair.comp (fst.comp snd))).pair
      (snd.comp (unpair.comp (snd.comp snd))))
    refine ⟨fun z => if p z = q z then (if p z = 0 then f (r z) else g (r z))
      else [(1,0)], Primrec.ite (Primrec.eq.comp hp hq)
        (Primrec.ite (Primrec.eq.comp hp (const _)) (hf.comp hr) (hg.comp hr)) (const _),?_⟩
    rintro x (i|i) (j|j) <;> simp [p,q,r, Shape.sum,Nat.unpair_pair,ef,eg] <;> rfl

def many (A : Term I J) (L : Shape) : Term (I.prod L) (J.prod L) where
  cell x := Matrix.blockDiagonal (fun _ : L.ty x => A.cell x)
  witness := by
    obtain ⟨f,hf,ef⟩ := A.witness
    let p (z : Loc) := (Nat.unpair z.2.1).2
    let q (z : Loc) := (Nat.unpair z.2.2).2
    let r (z : Loc) := (z.1,(Nat.unpair z.2.1).1,(Nat.unpair z.2.2).1)
    have hp : Primrec p := snd.comp (unpair.comp (fst.comp snd))
    have hq : Primrec q := snd.comp (unpair.comp (snd.comp snd))
    have hr : Primrec r := fst.pair ((fst.comp (unpair.comp (fst.comp snd))).pair
      (fst.comp (unpair.comp (snd.comp snd))))
    refine ⟨fun z => if p z = q z then f (r z) else [(1,0)],
      Primrec.ite (Primrec.eq.comp hp hq) (hf.comp hr) (const _),?_⟩
    rintro x ⟨i,a⟩ ⟨j,b⟩
    simp only [p,q,r,Shape.prod,Nat.unpair_pair,ef,Matrix.blockDiagonal_apply,(L.inj x).eq_iff]
    split_ifs <;> rfl

variable (x : Input) (V : ℕ → R)

@[simp] theorem read_coefficient (s : Input → Support) (hs : Primrec s) (a : Fin 3) :
    (coefficient s hs a).read x V = coeff R x.1.1 (s x) a := by
  ext i j
  simp only [read, coefficient, coeff, evalMatrix_apply, Matrix.of_apply]
  split_ifs <;> simp

@[simp] theorem read_diag (A : Term I J) (B : Term L M) :
    (A.diag B).read x V = Matrix.fromBlocks (A.read x V) 0 0 (B.read x V) := by
  ext i j
  cases i <;> cases j <;> simp [read,diag]

@[simp] theorem read_many (A : Term I J) (L : Shape) :
    (A.many L).read x V = Matrix.blockDiagonal (fun _ : L.ty x => A.read x V) := by
  ext i j
  simp only [read,many,evalMatrix_apply,Matrix.blockDiagonal_apply]
  split_ifs <;> simp

end Term
end Virtual.Syntax
