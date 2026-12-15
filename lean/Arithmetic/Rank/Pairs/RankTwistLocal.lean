import Arithmetic.Rank.Pairs.RankTwistOrder

/-!
Each output entry depends only on two of the 300 fixed tags, the
diagonal flag, and the three corresponding input entries.
-/
noncomputable section
namespace RankTwist
open RankLoop Orbit.Radical

abbrev Shape := Tripled Unit Unit
abbrev Face := Fin 5 × Space Unit Unit
abbrev Matrix3 (U : Type) := Fin 3 → Matrix U U ℤ

variable {U V : Type}

def layer (a : Layer Unit Unit) (x : U) : Layer U U :=
  a.elim (fun p => .inl (p.1,x)) (fun _ => .inr x)

def slot (s : Space Unit Unit) (x : U) : Space U U := (s.1,layer s.2 x)

def face (a : Face) (x : U) : Fin 5 × Space U U := (a.1,slot a.2 x)

def fill (a : Shape) (x : U) : Tripled U U := (face a.1 x,a.2)

def unpack : Tripled U U → Shape × U
  | ((i,(j,.inl (l,x))),k) => (((i,(j,.inl (l,()))),k),x)
  | ((i,(j,.inr x)),k) => (((i,(j,.inr ())),k),x)

def shapes (U : Type) : Shape × U ≃ Tripled U U where
  toFun p := fill p.1 p.2
  invFun := unpack
  left_inv := by rintro ⟨⟨⟨i,j,(⟨l,u⟩|v)⟩,k⟩,x⟩ <;> rfl
  right_inv := by rintro ⟨⟨i,j,(⟨l,u⟩|v)⟩,k⟩ <;> rfl

theorem layer_eq {a b : Layer Unit Unit} {x y : U} :
    layer a x = layer b y ↔ a = b ∧ x = y := by
  rcases a with ⟨l,u⟩|v <;> rcases b with ⟨m,w⟩|t <;> simp [layer]

theorem slot_eq {a b : Space Unit Unit} {x y : U} :
    slot a x = slot b y ↔ a = b ∧ x = y := by
  simp only [slot,layer_eq,← and_assoc,Prod.ext_iff]

theorem face_eq {a b : Face} {x y : U} :
    face a x = face b y ↔ a = b ∧ x = y := by
  rw [face,face,Prod.mk.injEq,slot_eq,← and_assoc,←Prod.ext_iff]

theorem fill_eq {a b : Shape} {x y : U} :
    fill a x = fill b y ↔ a = b ∧ x = y := by
  rw [fill,fill,Prod.mk.injEq,face_eq,and_right_comm,←Prod.ext_iff]

structure Agrees (A : Matrix3 U) (B : Matrix3 V) (x y : U) (z w : V) : Prop where
  eq : x = y ↔ z = w
  raw : ∀ i, A i x y = B i z w

namespace Agrees
variable [DecidableEq U] [DecidableEq V] {A : Matrix3 U} {B : Matrix3 V}
  {x y : U} {z w : V} (h : Agrees A B x y z w)
include h

theorem encoded (i : Fin 2) (a b : Layer Unit Unit) :
    encode A i (layer a x) (layer b y) = encode B i (layer a z) (layer b w) := by
  rcases a with ⟨l,u⟩|v <;> rcases b with ⟨m,s⟩|t <;> simp [layer,encode,h.eq,h.raw]

theorem built (i : Fin 2) (a b : Space Unit Unit) :
    build A i (slot a x) (slot b y) = build B i (slot a z) (slot b w) := by
  simp [build,twist,slot,Matrix.one_apply,layer_eq,h.eq,h.encoded]

theorem upper (i : Fin 5) (a b : Space Unit Unit) :
    RankStar.frame (build A) i (.inl (slot a x)) (slot b y) =
      RankStar.frame (build B) i (.inl (slot a z)) (slot b w) := by
  fin_cases i <;> simp [RankStar.frame,Matrix.one_apply,slot_eq,h.eq]

theorem lower (i : Fin 5) (a b : Space Unit Unit) :
    RankStar.frame (build A) i (.inr (slot a x)) (slot b y) =
      RankStar.frame (build B) i (.inr (slot a z)) (slot b w) := by
  fin_cases i <;> simp [RankStar.frame,Matrix.one_apply,slot_eq,h.eq,h.built]

theorem squared (i : Fin 5) (a b : Face) :
    RankStar.square (build A) i (face a x) (face b y) =
      RankStar.square (build B) i (face a z) (face b w) := by
  by_cases h₀ : a.1 = 0 <;> by_cases h₁ : a.1 = 1 <;>
    simp [RankStar.square,RankStar.pad,RankStar.row,RankStar.bundle,face,h₀,h₁,h.upper,h.lower]

theorem result (i : Fin 3) (a b : Shape) :
    output A i (fill a x) (fill b y) = output B i (fill a z) (fill b w) := by
  simp only [output,RankHom.Three.lift,Matrix.of_apply]
  simp [fill,face_eq,h.eq,h.squared]

end Agrees
end RankTwist
