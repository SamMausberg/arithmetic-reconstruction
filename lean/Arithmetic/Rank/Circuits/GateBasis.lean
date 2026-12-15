import Arithmetic.Rank.Circuits.GateData
import Arithmetic.Rank.Profiles.RootLayout

/-!
# Finite lists indexing arbitrary types

A list may represent a type with any number of duplicates. We take
the position of the name in its duplicate-free list for the final
graph numbering. This leaves the internal compiler free of ordering
requirements on the abstract gate indices.
-/

namespace RankUniversal.Graphs

variable {α β γ δ : Type*}

def Lists (l : List α) (f : β → α) : Prop :=
  ∀ x, x ∈ l ↔ ∃ i, f i = x

namespace Lists

variable {l : List α} {f : β → α} {m : List γ} {g : δ → γ}

theorem mem (h : Lists l f) (i : β) : f i ∈ l := (h _).2 ⟨i,rfl⟩

theorem map (h : Lists l f) (u : α → γ) : Lists (l.map u) (fun i => u (f i)) := by
  intro x
  simp only [List.mem_map,h _]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem product (h : Lists l f) (k : Lists m g) :
    Lists (l ×ˢ m) (fun p : β × δ => (f p.1,g p.2)) := by
  rintro ⟨x,y⟩
  rw [List.mem_product, h, k]
  constructor
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,e⟩
    exact ⟨⟨i,(Prod.mk.inj e).1⟩,⟨j,(Prod.mk.inj e).2⟩⟩

theorem append {n : List α} {u : γ → α} (h : Lists l f) (k : Lists n u) :
    Lists (l ++ n) (Sum.elim f u) := by
  intro x
  rw [List.mem_append,h,k]
  constructor
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩
  · rintro ⟨i|j,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨j,rfl⟩

theorem sum (h : Lists l f) (k : Lists m g) :
    Lists (l.map Sum.inl ++ m.map Sum.inr) (Sum.map f g) := by
  exact (h.map Sum.inl).append (k.map Sum.inr)

theorem option (h : Lists l f) : Lists (none :: l.map some) (Option.map f) := by
  rintro (_|x)
  · exact iff_of_true (List.mem_cons_self ..) ⟨none,rfl⟩
  · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, Option.some.injEq,
      exists_eq_right, h _]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨some i,rfl⟩
    · rintro ⟨_|i,e⟩
      · cases e
      · exact ⟨i,Option.some.inj e⟩

theorem flatMap {u : α → List γ} {T : β → Type*} {v : ∀ i, T i → γ}
    (h : Lists l f) (k : ∀ i, Lists (u (f i)) (v i)) :
    Lists (l.flatMap u) (fun p : Σ i, T i => v p.1 p.2) := by
  intro x
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨i,rfl⟩ := (h a).1 ha
    obtain ⟨j,rfl⟩ := (k i x).1 hx
    exact ⟨⟨i,j⟩,rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,h.mem i,(k i).mem j⟩

theorem bool : Lists [false,true] (id : Bool → Bool) := by
  intro x
  cases x <;> simp

theorem range (n : ℕ) : Lists (List.range n) (@Fin.val n) := by
  intro x
  rw [List.mem_range]
  exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩

variable [DecidableEq α]

theorem dedup (h : Lists l f) : Lists l.dedup f := by
  intro x
  rw [List.mem_dedup,h]

def number (h : Lists l f) (i : β) : Fin l.length :=
  ⟨l.idxOf (f i), List.idxOf_lt_length_iff.mpr (h.mem i)⟩

theorem get_number (h : Lists l f) (i : β) : l.get (h.number i) = f i :=
  List.idxOf_get _

theorem number_injective (h : Lists l f) (inj : Function.Injective f) :
    Function.Injective h.number := by
  intro i j e
  apply inj
  rw [← h.get_number i, ← h.get_number j, e]

theorem number_surjective (h : Lists l f) (nd : l.Nodup) :
    Function.Surjective h.number := by
  intro j
  obtain ⟨i,hi⟩ := (h _).1 (l.get_mem j)
  exact ⟨i, List.nodup_iff_injective_get.mp nd ((h.get_number i).trans hi)⟩

noncomputable def equiv (h : Lists l f) (inj : Function.Injective f) (nd : l.Nodup) :
    β ≃ Fin l.length :=
  Equiv.ofBijective h.number ⟨h.number_injective inj,h.number_surjective nd⟩

theorem card (h : Lists l f) (inj : Function.Injective f) [Fintype β] :
    Fintype.card β = l.dedup.length := by
  rw [Fintype.card_congr (h.dedup.equiv inj (List.nodup_dedup _)),Fintype.card_fin]

theorem card_le (h : Lists l f) (inj : Function.Injective f) [Fintype β] :
    Fintype.card β ≤ l.length := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (h.number_injective inj)

end Lists

end RankUniversal.Graphs
