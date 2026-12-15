import Arithmetic.Rank.Comparisons.RankHomCode

/-!
Two-loop representations encoding triples of arrows. The first loop
is a shift. The second loop returns a copy to the top of the chain,
tests its source vertex, and reads the three arrows.
-/
namespace RankLoop
open Module
variable {K : Type*} [Field K] {U V Y : Type}

abbrev Pair (D : Type) (R : Type*) := Fin 2 → Matrix D D R
abbrev Slots (U V : Type) := Fin 5 × (U ⊕ V)

def tail (i : Fin 3) : Fin 5 := ⟨i.val + 2,by omega⟩
def tag (a : Fin 5) : Fin 3 := ⟨a.val - 2,by omega⟩

@[simp] theorem tail_ne_zero (i : Fin 3) : tail i ≠ 0 := by simp [tail]
@[simp] theorem tail_ne_one (i : Fin 3) : tail i ≠ 1 := by
  intro h; have hh := congrArg Fin.val h; simp [tail] at hh
@[simp] theorem tag_tail (i : Fin 3) : tag (tail i) = i := by ext; simp [tail,tag]

theorem slots_cases (j : Fin 5) : j = 0 ∨ j = 1 ∨ ∃ i : Fin 3, j = tail i := by
  by_cases h0 : j = 0
  · exact Or.inl h0
  by_cases h1 : j = 1
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ⟨tag j,?_⟩)
  apply Fin.ext
  simp only [tail,tag]
  omega

section
variable {R : Type*} [Zero R] [One R] [DecidableEq U] [DecidableEq V]

def shift : Matrix (Slots U V) (Slots U V) R := Matrix.of fun a b =>
  if a.1.val + 1 = b.1.val ∧ a.2 = b.2 then 1 else 0

def read (A : Fin 3 → Matrix V U R) :
    Matrix (Slots U V) (Slots U V) R := Matrix.of fun a b =>
  if b.1 = 0 then (if a = (4,b.2) then 1 else 0)
  else if b.1 = 1 then
    match b.2 with
    | .inl u => if a = (0,Sum.inl u) then 1 else 0
    | .inr _ => 0
  else
    match a.2,b.2 with
    | .inr v,.inl u => if a.1 = 0 then A (tag b.1) v u else 0
    | _,_ => 0

def embed (A : Fin 3 → Matrix V U R) : Pair (Slots U V) R :=
  fun t => if t = 0 then shift else read A

@[simp] theorem embed_zero (A : Fin 3 → Matrix V U R) : embed A 0 = shift := rfl
@[simp] theorem embed_one (A : Fin 3 → Matrix V U R) : embed A 1 = read A := rfl

end

theorem cast_embed [DecidableEq U] [DecidableEq V] (A : Fin 3 → Matrix V U ℤ) :
    RankHom.cast K (embed A) = embed (RankHom.cast K A) := by
  funext t
  fin_cases t
  · ext a b
    simp [RankHom.cast,shift]
  · ext ⟨a,u|v⟩ ⟨b,w|x⟩ <;> simp [RankHom.cast,read]

noncomputable section
variable {D : Type} [Fintype D] [Fintype Y]

def Hom (A : Pair D K) (X : Pair Y K) : Submodule K (Matrix Y D K) where
  carrier := {p | ∀ i, p * A i = X i * p}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro p q hp hq i
    simp only [Matrix.add_mul,Matrix.mul_add,hp i,hq i]
  smul_mem' := by
    intro r p hp i
    simp only [Matrix.smul_mul,Matrix.mul_smul,hp i]

theorem mem_hom {A : Pair D K} {X : Pair Y K} {p : Matrix Y D K} :
    p ∈ Hom A X ↔ ∀ i, p * A i = X i * p := Iff.rfl

def Order (A B : Pair D K) : Prop :=
  ∀ (r : ℕ) (X : Pair (Fin r) K), finrank K (Hom A X) ≤ finrank K (Hom B X)

end
end RankLoop
