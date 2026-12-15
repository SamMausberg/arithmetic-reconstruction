import Arithmetic.Rank.Comparisons.RankHomCompare
import Arithmetic.Rank.Circuits.GateBasis

/-! Typed finite names for selector coordinates. -/
namespace RankHom.Render
open RankLinear RankUniversal.Graphs
noncomputable section
variable {I J L A B C : Type}

structure Names (I A : Type) (l : List A) where
  f : I → A
  covers : Lists l f
  inj : Function.Injective f

def plus (a : List A) (b : List B) := a.map Sum.inl ++ b.map Sum.inr

def opt (a : List A) := none :: a.map some

namespace Names
variable {l : List A} {r : List B}

def fin (n : ℕ) : Names (Fin n) ℕ (List.range n) :=
  ⟨_,Lists.range n,Fin.val_injective⟩

def prod (a : Names I A l) (b : Names J B r) : Names (I × J) (A × B) (l ×ˢ r) :=
  ⟨_,a.covers.product b.covers,by
    intro i j h
    exact Prod.ext (a.inj (Prod.mk.inj h).1) (b.inj (Prod.mk.inj h).2)⟩

def sum (a : Names I A l) (b : Names J B r) : Names (I ⊕ J) (A ⊕ B) (plus l r) :=
  ⟨_,a.covers.sum b.covers,by
    rintro (i|i) (j|j) <;> simp [a.inj.eq_iff,b.inj.eq_iff]⟩

def option (a : Names I A l) : Names (Option I) (Option A) (opt l) :=
  ⟨_,a.covers.option,by rintro (_|i) (_|j) <;> simp [a.inj.eq_iff]⟩

def equiv [DecidableEq A] (a : Names I A l) : I ≃ Fin l.dedup.length :=
  a.covers.dedup.equiv a.inj (List.nodup_dedup _)

end Names

variable {l : List A} {r : List B} {s : List C}

def Shows (a : Names I A l) (b : Names J B r)
    (F : Selector I J) (S : Selector A B) :=
  ∀ i j, S.pick (b.f i) (b.f j) = (F.pick i j).map (Prod.map a.f a.f)

def replicate (S : Selector A B) : Selector A (ℕ × B) :=
  ⟨fun p q => if p.1 = q.1 then S.pick p.2 q.2 else none⟩

namespace Shows
variable {a : Names I A l} {b : Names J B r} {c : Names L C s}
    {F : Selector I J} {S : Selector A B} {G : Selector I L} {T : Selector A C}

theorem direct (h : Shows a b F S) (g : Shows a c G T) :
    Shows a (b.sum c) (F.direct G) (S.direct T) := by
  rintro (i|i) (j|j)
  · exact h _ _
  · rfl
  · rfl
  · exact g _ _

theorem copies (h : Shows a b F S) (n : ℕ) :
    Shows a ((Names.fin n).prod b) (F.copies n) (replicate S) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩
  change (if i.val = i'.val then S.pick (b.f j) (b.f j') else none) = _
  by_cases he : i = i' <;> simp [Selector.copies,Fin.val_inj,he,h j j']

theorem zero (a : Names I A l) (b : Names J B r) :
    Shows a b (empty I J) (empty A B) := fun _ _ => rfl

theorem identity (a : Names I A l) : Shows a a (unit I) (unit A) := fun _ _ => rfl

end Shows
end
end RankHom.Render
