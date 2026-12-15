import Arithmetic.Readers.StorageLower

/-!
An explicit deterministic adaptive model. On realized inputs the address
in each slot depends only on the preceding replies. A 'none' issues no
probe, so a short execution can be padded to the budget. No conditions
are needed on unreachable paths. A fixed linear code is a special case.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]

def reply {n : ℕ} (s : V → C → K) (u : V → Fin n → Option C) (x : V) (i : Fin n) :=
  (u x i).map (s x)

/-- An execution schedule with its causal and exact decoding properties. -/
structure Adaptive (L : Submodule K V) (s : V → C → K)
    (u : V → Fin (demand L) → Option C) : Prop where
  causal : ∀ x y i, (∀ j, j < i → reply s u x j = reply s u y j) → u x i = u y i
  correct : ∀ x y, (∀ i, reply s u x i = reply s u y i) → x-y ∈ L

def transcript {n : ℕ} (s : V → C → K) (u : V → Fin n → Option C) (x : V) (c : C) :=
  if ∃ i, u x i = some c then some (s x c) else none

variable {L : Submodule K V} {s : V → C → K}
variable {u : V → Fin (demand L) → Option C}

lemma fits_reply {x : V} {z : C → K} (h : Fits (transcript s u x) z)
    (i : Fin (demand L)) : reply s u x i = (u x i).map z := by
  unfold reply
  cases e : u x i with
  | none => rfl
  | some c =>
    have p := h c (s x c) (if_pos ⟨i,e⟩)
    simp [p]

lemma Adaptive.separates (R : Adaptive L s u) : Separates L (transcript s u) := by
  intro x y z hx hy
  apply R.correct
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have p := R.causal x y i ih
    rw [fits_reply hx i,fits_reply hy i,p]

variable [Fintype C]

omit [Field K] [AddCommGroup V] [Module K V] in
lemma transcript_budget {n : ℕ} (s : V → C → K) (u : V → Fin n → Option C) :
    Budget n (transcript s u) := by
  intro x
  have ep (c : reads (transcript s u x)) : ∃ i, u x i = some c.1 := by
    by_contra p
    have h := (Finset.mem_filter.mp c.property).2
    exact h (if_neg p)
  let f : reads (transcript s u x) → Fin n := fun c => (ep c).choose
  have step (c : reads (transcript s u x)) : u x (f c) = some c.1 := (ep c).choose_spec
  have hf : Function.Injective f := by
    intro c d h
    exact Subtype.ext (Option.some.inj
      ((step c).symm.trans ((congrArg (u x) h).trans (step d))))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

lemma Adaptive.reader (R : Adaptive L s u) : Reader L s (transcript s u) := by
  refine ⟨?_,R.separates,transcript_budget _ _⟩
  intro x c a h
  unfold transcript at h
  split at h
  · exact Option.some.inj h
  · cases h

variable [Fintype K] [Fintype V]
variable {A B D E : Submodule K V}
variable {ua : V → Fin (demand A) → Option C} {ub : V → Fin (demand B) → Option C}
variable {ud : V → Fin (demand D) → Option C} {ue : V → Fin (demand E) → Option C}

/-- Every four-reader saturated deterministic adaptive store obeys the
closed four-reader lower bound, at the given block length. -/
theorem Adaptive.four_lower (P : Adaptive A s ua) (Q : Adaptive B s ub)
    (J : Adaptive D s ud) (W : Adaptive E s ue) :
    ⌈fourRate A B D E⌉₊ ≤ Fintype.card C :=
  P.reader.four_lower Q.reader J.reader W.reader

end ExactStorage
end
