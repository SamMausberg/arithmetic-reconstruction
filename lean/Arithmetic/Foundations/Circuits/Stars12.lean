import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A star per column. A label a indexes one cycle, so its bit is shared by
every column of this projection. The centre and every leaf must be covered
exactly once. The resulting equivalence also keeps track of multiplicities. -/
namespace StarColumns
open scoped Classical

variable {I A B : Type}

def Covers (x : A → Prop) (u : I → I × A) : Prop :=
  (∃! a, x a) ∧ (∀ j a, x a → ∃! i, u i = (j,a)) ∧
  (∀ i, x (u i).2)

theorem decode {x : A → Prop} {u : I → I × A} (h : Covers x u) :
    ∃ a, x = (· = a) ∧ (∀ i, (u i).2 = a) ∧ Function.Bijective (fun i => (u i).1) := by
  obtain ⟨⟨a,ha,hu⟩, hc, ht⟩ := h
  have he (i : I) : (u i).2 = a := hu _ (ht i)
  refine ⟨a, funext (fun b => propext ⟨hu b, by rintro rfl; exact ha⟩), he, ?_, ?_⟩
  · intro i j hij
    exact (hc (u j).1 a ha).unique (Prod.ext hij (he i)) (Prod.ext rfl (he j))
  · intro j
    obtain ⟨i,hi,_⟩ := hc j a ha
    exact ⟨i, congrArg Prod.fst hi⟩

variable (E : A → B → I → I → I → Prop)

abbrev Old (a : A) (b : B) := {p : Equiv.Perm I × Equiv.Perm I //
    ∀ i, E a b i (p.1 i) (p.2 i)}
abbrev Record (I A B : Type) :=
  (A → Prop) × (B → Prop) × (I → I × A) × (I → I × B)
def Valid (s : Record I A B) : Prop :=
  Covers s.1 s.2.2.1 ∧ Covers s.2.1 s.2.2.2 ∧
  (∀ i, E (s.2.2.1 i).2 (s.2.2.2 i).2 i (s.2.2.1 i).1 (s.2.2.2 i).1)
abbrev New := {s : Record I A B // Valid E s}

def encode (r : Σ a : A, Σ b : B, Old E a b) : New E :=
  ⟨((· = r.1), (· = r.2.1),
      fun i => (r.2.2.val.1 i, r.1), fun i => (r.2.2.val.2 i, r.2.1)), by
    refine ⟨⟨⟨_,rfl,fun _ h => h⟩, ?_, fun _ => rfl⟩,
      ⟨⟨_,rfl,fun _ h => h⟩, ?_, fun _ => rfl⟩, r.2.2.property⟩
    · intro j a ha
      change a = r.1 at ha
      subst a
      exact ⟨r.2.2.val.1.symm j, Prod.ext (Equiv.apply_symm_apply _ _) rfl,
        fun _ h => r.2.2.val.1.injective ((congrArg Prod.fst h).trans
          (r.2.2.val.1.apply_symm_apply j).symm)⟩
    · intro j b hb
      change b = r.2.1 at hb
      subst b
      exact ⟨r.2.2.val.2.symm j, Prod.ext (Equiv.apply_symm_apply _ _) rfl,
        fun _ h => r.2.2.val.2.injective ((congrArg Prod.fst h).trans
          (r.2.2.val.2.apply_symm_apply j).symm)⟩⟩

theorem one_to_one : Function.Injective (encode E) := by
  rintro ⟨a,b,p⟩ ⟨a',b',p'⟩ h
  have H := congrArg Subtype.val h
  have hA : (fun i : A => i = a) = (fun i => i = a') := congrArg Prod.fst H
  have hB : (fun i : B => i = b) = (fun i => i = b') := congrArg (fun z => z.2.1) H
  have ea : a = a' := (congrFun hA a).mp rfl
  have eb : b = b' := (congrFun hB b).mp rfl
  subst a' b'
  have ep : p = p' := by
    apply Subtype.ext
    apply Prod.ext
    · exact Equiv.ext fun i => congrArg (fun z => (z.2.2.1 i).1) H
    · exact Equiv.ext fun i => congrArg (fun z => (z.2.2.2 i).1) H
  rw [ep]

theorem onto : Function.Surjective (encode E) := by
  rintro ⟨⟨x,y,u,v⟩, hu,hv,h⟩
  obtain ⟨a,hx,ha,hp⟩ := decode hu
  obtain ⟨b,hy,hb,hq⟩ := decode hv
  let p := Equiv.ofBijective _ hp
  let q := Equiv.ofBijective _ hq
  have label (i : I) : E a b i (p i) (q i) := by
    have hh := h i
    rw [ha i, hb i] at hh
    exact hh
  refine ⟨⟨a,b,⟨(p,q),label⟩⟩, Subtype.ext ?_⟩
  exact Prod.ext hx.symm (Prod.ext hy.symm (Prod.ext
    (funext fun i => Prod.ext rfl (ha i).symm)
    (funext fun i => Prod.ext rfl (hb i).symm)))

set_option synthInstance.maxSize 1024 in
theorem sum_rule [Fintype I] [Fintype A] [Fintype B] :
    Fintype.card (New E) = ∑ a : A, ∑ b : B, Fintype.card (Old E a b) := by
  let e := Equiv.ofBijective (encode E) ⟨one_to_one E, onto E⟩
  rw [Fintype.card_congr e.symm, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Fintype.card_sigma

end StarColumns
