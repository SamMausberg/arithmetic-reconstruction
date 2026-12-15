import Arithmetic.Rank.Decidability.RankSigmaPostfix
import Arithmetic.Rank.Decidability.RankSigmaDescent

/-!
A certificate supplies a positive block size, a proposed rank upper
bound, a substitution, and the two factors of the expanded matrix.
Equality of the finite certificates with the algebraic problem is proved
via descent to the coded prime subfield.
-/
namespace RankUniversal.Postfix
open NCPoly Coeff Table

abbrev Witness := ℕ × ℕ × List Table × List Table × List Table

def check (p : ℕ) (s : Instance) (w : Witness) (i j : ℕ) :=
  same p w.1 ((tableOps p w.1 s.1 w.2.2.1).run (word s i j))
    (product p w.1 w.2.1 (w.2.2.2.1.getD i []) (w.2.2.2.2.getD j []))

def Valid (p : ℕ) (s : Instance) (w : Witness) :=
  0 < w.1 ∧ ∀ i < s.2.1, ∀ j < s.2.2.1, check p s w i j

noncomputable section
variable (K : Type*) [Field K] (s : Instance)
local notation "P" => prime K
local notation "p" => ringChar K

def left (w : Witness) : Matrix (Fin s.2.1 × Fin w.1) (Fin w.2.1) P :=
  Matrix.of fun i j => readMat K w.1 w.2.1 (w.2.2.2.1.getD i.1 []) i.2 j

def right (w : Witness) : Matrix (Fin w.2.1) (Fin s.2.2.1 × Fin w.1) P :=
  Matrix.of fun i j => readMat K w.2.1 w.1 (w.2.2.2.2.getD j.1 []) i j.2

def proposal (w : Witness) := assignment K w.1 s.1 w.2.2.1

theorem check_iff (w : Witness) (i : Fin s.2.1) (j : Fin s.2.2.1) :
    check p s w i j ↔ ∀ a b,
      NCPoly.expand (matrix s) (proposal K s w) (i,a) (j,b) =
        (left K s w * right K s w) (i,a) (j,b) := by
  rw [check,Table.same_iff K,evaluate,read_product]
  constructor
  · intro h a b
    exact congrArg (fun M => M a b) h
  · intro h
    apply Matrix.ext
    exact h

theorem valid_iff (w : Witness) :
    Valid p s w ↔ 0 < w.1 ∧
      NCPoly.expand (matrix s) (proposal K s w) = left K s w * right K s w := by
  rw [Valid]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    exact (check_iff K s w i j).mp (h _ i.isLt _ j.isLt) a b
  · intro h i hi j hj
    apply (check_iff K s w ⟨i,hi⟩ ⟨j,hj⟩).mpr
    intro a b
    rw [h]

theorem pack {m n r : ℕ} (A : Fin m → Matrix (Fin n) (Fin r) P) :
    ∃ T : List Table, ∀ i : Fin m, readMat K n r (T.getD i []) = A i := by
  choose f hf using fun i => Table.onto K n r (A i)
  let g (i : ℕ) := if h : i < m then f ⟨i,h⟩ else []
  refine ⟨seq m g,fun i => ?_⟩
  rw [seq_get i.isLt]
  simpa [g,i.isLt] using hf i

def ratio (w : Witness) : ℝ := (w.2.1 : ℝ)/w.1

def certificates (q : ℕ) (s : Instance) : Set ℝ :=
  {v | ∃ w : Witness, Valid q s w ∧ v = ratio w}

theorem encode_cost : NCPoly.costs P (matrix s) ⊆ certificates p s := by
  rintro _ ⟨n,hn,X,rfl⟩
  obtain ⟨A,B,h⟩ := rank_factors (expand (matrix s) X)
  obtain ⟨U,hu⟩ := pack K X
  obtain ⟨V,hv⟩ := pack K (fun i : Fin s.2.1 => Matrix.of (fun a b => A (i,a) b))
  obtain ⟨W,hw⟩ := pack K (fun j : Fin s.2.2.1 => Matrix.of (fun a b => B a (j,b)))
  let w : Witness := (n,NCPoly.rank (matrix s) X,U,V,W)
  have he : proposal K s w = X := funext hu
  have ha : left K s w = A := by
    apply Matrix.ext
    rintro ⟨i,a⟩ b
    exact congrArg (fun M => M a b) (hv i)
  have hb : right K s w = B := by
    apply Matrix.ext
    rintro a ⟨j,b⟩
    exact congrArg (fun M => M a b) (hw j)
  refine ⟨w,(valid_iff K s w).mpr ⟨hn,?_⟩,rfl⟩
  rw [he,ha,hb]
  exact h

theorem certificate_cost {v : ℝ} (h : v ∈ certificates p s) :
    ∃ w ∈ NCPoly.costs P (matrix s), w ≤ v := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨hn,hf⟩ := (valid_iff K s u).mp hu
  refine ⟨_,⟨u.1,hn,proposal K s u,rfl⟩,?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_of_factor hf)) (by positivity)

theorem least_iff (v : ℝ) :
    IsLeast (NCPoly.costs K (matrix s)) v ↔ IsLeast (certificates p s) v := by
  rw [← least_extension (matrix s) P K v]
  constructor
  · intro h
    refine ⟨encode_cost K s h.1,?_⟩
    intro x hx
    obtain ⟨y,hy,hle⟩ := certificate_cost K s hx
    exact (h.2 hy).trans hle
  · intro h
    obtain ⟨y,hy,hle⟩ := certificate_cost K s h.1
    have he := le_antisymm hle (h.2 (encode_cost K s hy))
    exact ⟨he ▸ hy,fun _ hx => h.2 (encode_cost K s hx)⟩

end
end RankUniversal.Postfix
