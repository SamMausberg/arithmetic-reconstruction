import Arithmetic.Rank.Profiles.HoleProfile

/-! A scalar pattern with one freely assignable matrix at each blank. -/
noncomputable section
namespace IndependentHoles.Layout
open Module Sum
abbrev Row (R C G : Type) := Unit ⊕ R ⊕ (R × C) ⊕ G ⊕ (R × C) ⊕ (R × C)
abbrev Col (R C G : Type) := Unit ⊕ R ⊕ (R × C) ⊕ G ⊕ C ⊕ Unit
abbrev Rows (I R C G : Type) := R ⊕ I × Row R C G
abbrev Cols (I R C G : Type) := I × Col R C G

variable {K R C G E I : Type} [Field K] [AddCommGroup E] [Module K E]

local notation "p₀" => inl ()
local notation "p₁" => (fun i => inr (inl i))
local notation "p₂" => (fun i => inr (inr (inl i)))
local notation "p₃" => (fun i => inr (inr (inr (inl i))))
local notation "p₄" => (fun i => inr (inr (inr (inr (inl i)))))
local notation "p₅" => (fun i => inr (inr (inr (inr (inr i)))))

def input (p : Pivots R C G E) (v : Columns C E) : Col R C G → E :=
  Sum.elim (fun _ => p.1) (Sum.elim p.2.1
    (Sum.elim (fun t => p.2.2.1 t.1 t.2) (Sum.elim p.2.2.2 (Sum.elim v.1 (fun _ => v.2)))))

def result (p : Pivots R C G E) (v : PrivateRows R C E) : Row R C G → E :=
  Sum.elim (fun _ => p.1) (Sum.elim p.2.1 (Sum.elim (fun t => p.2.2.1 t.1 t.2)
    (Sum.elim p.2.2.2 (Sum.elim (fun t => v.1 t.1 t.2) (fun t => v.2 t.1 t.2)))))

abbrev Slots (K R C G E : Type) [Field K] [AddCommGroup E] [Module K E] :=
  Row R C G → Col R C G → End K E

def read (s : Slots K R C G E) : Blanks K R C G E where
  z i j := s (p₁ i) (p₄ j)
  y i j := s (p₂ (i,j)) (p₅ ())
  x g := s (p₃ g) (p₅ ())
  u i j := -s (p₄ (i,j)) p₀
  off i j k := s (p₄ (i,j)) (p₄ k)
  row i j k := s (p₅ (i,j)) (p₄ k)

def write (q : Blanks K R C G E) : Slots K R C G E :=
  Sum.elim (fun _ _ => 0) (Sum.elim
    (fun i => Sum.elim (fun _ => 0) (Sum.elim 0 (Sum.elim 0
      (Sum.elim 0 (Sum.elim (q.z i) 0)))))
    (Sum.elim (fun t => Sum.elim 0 (Sum.elim 0 (Sum.elim 0
      (Sum.elim 0 (Sum.elim 0 (fun _ => q.y t.1 t.2))))))
    (Sum.elim (fun g => Sum.elim 0 (Sum.elim 0 (Sum.elim 0
      (Sum.elim 0 (Sum.elim 0 (fun _ => q.x g))))))
    (Sum.elim (fun t => Sum.elim (fun _ => -q.u t.1 t.2) (Sum.elim 0 (Sum.elim 0
      (Sum.elim 0 (Sum.elim (q.off t.1 t.2) 0)))))
      (fun t => Sum.elim 0 (Sum.elim 0 (Sum.elim 0
        (Sum.elim 0 (Sum.elim (q.row t.1 t.2) 0)))))))))

theorem read_write (q : Blanks K R C G E) : read (write q) = q := by
  simp [read,write]

variable [DecidableEq R] [DecidableEq C] [DecidableEq G]

def cell (L : Pencil K R C G) : Row R C G → Col R C G → Option K :=
  Sum.elim (fun _ => Sum.elim (fun _ => some 1) (Sum.elim (fun _ => some 0)
    (Sum.elim (fun _ => some 0) (Sum.elim (fun _ => some 0) (fun _ => some 1)))))
    (Sum.elim
    (fun i => Sum.elim (fun _ => some 0) (Sum.elim (fun j => some (if j=i then 1 else 0))
      (Sum.elim (fun _ => some 0) (Sum.elim (fun _ => some 0)
        (Sum.elim (fun _ => none) (fun _ => some 0))))))
    (Sum.elim (fun t => Sum.elim (fun _ => some 0) (Sum.elim (fun _ => some 0)
      (Sum.elim (fun k => some (if k=t then 1 else 0)) (Sum.elim (fun _ => some 0)
        (Sum.elim (fun _ => some 0) (fun _ => none))))))
    (Sum.elim (fun g => Sum.elim (fun _ => some 0) (Sum.elim (fun _ => some 0)
      (Sum.elim (fun _ => some 0) (Sum.elim (fun k => some (if k=g then 1 else 0))
        (Sum.elim (fun _ => some 0) (fun _ => none))))))
    (Sum.elim (fun t => Sum.elim (fun _ => none)
      (Sum.elim (fun i => some (if i=t.1 then 1 else 0))
      (Sum.elim (fun k => some (if k=t then 1 else 0)) (Sum.elim (fun _ => some 0)
        (Sum.elim (fun j => if j=t.2 then some 0 else none) (fun _ => some 0))))))
      (fun t => Sum.elim (fun _ => some 0) (Sum.elim (fun _ => some 0)
      (Sum.elim (fun k => some (if k=t then 1 else 0)) (Sum.elim (fun g => some (-L.c t.1 t.2 g))
        (Sum.elim (fun _ => none) (fun _ => some (L.h t.1 t.2)))))))))))

def value (a : Option K) (u : End K E) : End K E :=
  a.elim u (fun k => k • LinearMap.id)

theorem value_some (a : K) (f : End K E) (x : E) : value (some a) f x = a • x := rfl
theorem value_none (f : End K E) (x : E) : value none f x = f x := rfl
theorem value_off (p : Prop) [Decidable p] (f : End K E) (x : E) :
    value (if p then some 0 else none) f x = (if p then (0 : End K E) else f) x := by
  split <;> simp [value]

variable [Fintype R] [Fintype C] [Fintype G]

set_option maxHeartbeats 900000 in
theorem cell_action (L : Pencil K R C G) (s : Slots K R C G E)
    (p : Pivots R C G E) (v : Columns C E) (r : Row R C G) :
    (∑ j, value (cell L r j) (s r j) (input p v j)) =
      result (p + B (read s) v) (A L (read s) p + D L (read s) v) r := by
  rcases r with ⟨⟩ | i | ⟨i,j⟩ | g | ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [Col,Fintype.sum_sum_type,value_some,value_none,value_off,input,result,cell,B,A,D,read,
      NCPoly.blockOp_apply,ite_smul]
  all_goals abel

end IndependentHoles.Layout
