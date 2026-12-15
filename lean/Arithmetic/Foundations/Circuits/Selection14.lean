import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-!
# Selecting the names
The surviving assignments are indexed by supersets. This module proves the
downward-closure identity and both directions of the two-quantifier reduction
after the polynomial construction has established that interpretation.
-/

namespace Selection14

variable {ι W : Type*} [DecidableEq ι] [Fintype ι]

def survives {α : Type*} (C : Finset α → W → Prop) (S : Finset α) : Prop :=
  ∃ T, S ⊆ T ∧ ∃ w, C T w

theorem downward {α : Type*} (C : Finset α → W → Prop)
    {S U : Finset α} (hs : S ⊆ U) (hu : survives C U) : survives C S := by
  obtain ⟨T, ht, hw⟩ := hu
  exact ⟨T, hs.trans ht, hw⟩

theorem downward_exact {α : Type*} (C : Finset α → W → Prop)
    (closed : ∀ S T, S ⊆ T → (∃ w, C T w) → ∃ w, C S w) (S : Finset α) :
    survives C S ↔ ∃ w, C S w := by
  constructor
  · rintro ⟨T, ht, hw⟩
    exact closed S T ht hw
  · exact fun hw => ⟨S, Finset.Subset.rfl, hw⟩

def tag (x : ι → Bool) : Finset (ι × Bool) :=
  Finset.univ.image (fun i => (i, x i))

@[simp] theorem mem_tag (x : ι → Bool) (i : ι) (b : Bool) :
    (i,b) ∈ tag x ↔ x i = b := by
  simp [tag]

@[simp] theorem card_tag (x : ι → Bool) : (tag x).card = Fintype.card ι := by
  unfold tag
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  exact Finset.card_univ

def hit (T : Finset (ι × Bool)) : Prop := ∀ i, ∃ b, (i,b) ∈ T

theorem exact_budget (T : Finset (ι × Bool)) (h : hit T)
    (ht : T.card ≤ Fintype.card ι) : ∃ x, tag x = T := by
  choose x hx using h
  refine ⟨x, Finset.eq_of_subset_of_card_le ?_ (by simpa using ht)⟩
  rintro ⟨i,b⟩ hb
  rw [← (mem_tag x i b).mp hb]
  exact hx i

def bad (B : (ι → Bool) → W → Prop) (T : Finset (ι × Bool)) (w : W) : Prop :=
  ¬ hit T ∨ ∃ x, tag x = T ∧ ¬ B x w

theorem budget_iff [Nonempty W] (B : (ι → Bool) → W → Prop) :
    (∃ S, S.card ≤ Fintype.card ι ∧ ¬ survives (bad B) S) ↔
    (∃ x, ∀ w, B x w) := by
  classical
  constructor
  · rintro ⟨S, hs, hn⟩
    have hitS : hit S := by
      by_contra hm
      obtain ⟨w⟩ := (inferInstance : Nonempty W)
      exact hn ⟨S, Finset.Subset.rfl, w, Or.inl hm⟩
    obtain ⟨x,rfl⟩ := exact_budget S hitS hs
    refine ⟨x, fun w => ?_⟩
    by_contra hm
    exact hn ⟨tag x, Finset.Subset.rfl, w, Or.inr ⟨x,rfl,hm⟩⟩
  · rintro ⟨x,hx⟩
    refine ⟨tag x, (card_tag x).le, ?_⟩
    rintro ⟨T,ht,w,hw⟩
    have present : ∀ i, (i,x i) ∈ T := fun i => ht (by simp)
    rcases hw with hm|⟨y,rfl,hy⟩
    · exact hm (fun i => ⟨x i, present i⟩)
    · have heq : y = x := funext (fun i => (mem_tag y i (x i)).mp (present i))
      subst y
      exact hy (hx w)

end Selection14
