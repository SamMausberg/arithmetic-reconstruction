import Arithmetic.Arrangements.ExactSequences.VirtualBlock
import Arithmetic.Rank.Decidability.RankStrictCompiler

/-!
Uniform finite row and column types. Sums and products of index sets
are allowed without performing arithmetic on sizes inside proofs.
-/
noncomputable section
namespace Virtual.Syntax
open RankHom Primrec

abbrev Params := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Input := Code × Params

structure Shape where
  ty : Input → Type
  ft : ∀ x, Fintype (ty x)
  de : ∀ x, DecidableEq (ty x)
  items : ∀ x, List (ty x)
  nodup : ∀ x, (items x).Nodup
  covers : ∀ x i, i ∈ items x
  code : ∀ x, ty x → ℕ
  inj : ∀ x, Function.Injective (code x)
  print : Primrec fun x => (items x).map (code x)

attribute [instance] Shape.ft Shape.de

namespace Shape
variable (I J : Shape)
def ids (x : Input) := (I.items x).map (I.code x)

def dim (n : Input → ℕ) (hn : Primrec n) : Shape where
  ty x := Fin (n x)
  ft _ := inferInstance
  de _ := inferInstance
  items x := List.finRange (n x)
  nodup _ := List.nodup_finRange _
  covers _ i := List.mem_finRange i
  code _ := Fin.val
  inj _ := Fin.val_injective
  print := (list_range.comp hn).of_eq fun _ => (List.map_coe_finRange _).symm

def sum : Shape where
  ty x := I.ty x ⊕ J.ty x
  ft _ := inferInstance
  de _ := inferInstance
  items x := (I.items x).map Sum.inl ++ (J.items x).map Sum.inr
  nodup x := by
    refine List.nodup_append.mpr ⟨(I.nodup x).map Sum.inl_injective,
      (J.nodup x).map Sum.inr_injective,?_⟩
    simp
  covers x i := by cases i <;> simp [I.covers,J.covers]
  code x := Sum.elim (fun i => Nat.pair 0 (I.code x i)) (fun j => Nat.pair 1 (J.code x j))
  inj x := by
    rintro (a|a) (b|b) h <;> simp [Nat.pair_eq_pair] at h ⊢
    · exact I.inj x h
    · exact J.inj x h
  print := by
    have h₁ := list_map (g := fun (_ : Input) (i : ℕ) => Nat.pair 0 i) I.print
      (Primrec₂.mk (Primrec₂.natPair.comp (const 0) snd))
    have h₂ := list_map (g := fun (_ : Input) (i : ℕ) => Nat.pair 1 i) J.print
      (Primrec₂.mk (Primrec₂.natPair.comp (const 1) snd))
    apply (list_append.comp h₁ h₂).of_eq
    intro x
    simp only [List.map_append,List.map_map]
    rfl

def prod : Shape where
  ty x := I.ty x × J.ty x
  ft _ := inferInstance
  de _ := inferInstance
  items x := (I.items x).product (J.items x)
  nodup x := (I.nodup x).product (J.nodup x)
  covers x i := by rcases i with ⟨a,b⟩; exact List.mem_product.mpr ⟨I.covers _ _,J.covers _ _⟩
  code x i := Nat.pair (I.code x i.1) (J.code x i.2)
  inj x := by
    intro a b h
    have he := Nat.pair_eq_pair.mp h
    exact Prod.ext (I.inj x he.1) (J.inj x he.2)
  print := by
    have h := list_flatMap (g := fun x (i : ℕ) => (J.ids x).map (Nat.pair i)) I.print
      (Primrec₂.mk (list_map (J.print.comp fst)
        (Primrec₂.mk (Primrec₂.natPair.comp (snd.comp fst) snd))))
    apply h.of_eq
    intro x
    simp only [ids,List.product,List.flatMap_map,List.map_flatMap,List.map_map]
    rfl

end Shape
end Virtual.Syntax
