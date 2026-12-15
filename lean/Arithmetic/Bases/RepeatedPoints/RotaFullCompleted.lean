import Arithmetic.Bases.RepeatedPoints.RotaFullPassRound

/-! Completion of the passive part of a block assignment. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pass
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X} {Z : Action β ι L h}


def paste (Z : Action β ι L h) (g : Draw β ι L h) (a : Action β ι L h)
    (s : Block L h) (i : ι) : Set β :=
  {p | Z i p = some s ∨ g p i = some s ∨ a i p = some s}

variable {D : Delivery X Y Z} {g : Draw β ι L h} {a : Action β ι L h}
  (H : Special X Y Z) (F : First D g) (A : Settled X Y Z g a)

include H F A in
lemma source (i : ι) (p : β) : p ∈ B i ↔ ∃ s, p ∈ paste Z g a s i := by
  constructor
  · intro hp
    cases hz : Z i p with
    | some s => exact ⟨s,.inl hz⟩
    | none =>
      cases hg : g p i with
      | some s => exact ⟨s,.inr (.inl hg)⟩
      | none =>
        have hh := (A.row i).full p ⟨⟨hp,hz⟩,hg⟩
        cases ha : a i p with
        | some s => exact ⟨s,.inr (.inr ha)⟩
        | none => exact (hh ha).elim
  rintro ⟨s,hz|hg|ha⟩
  · exact (H.allowed i p s hz).1
  · exact (F.took hg).1.1
  exact ((A.row i).allowed p s ha).1.1.1

include F A in
lemma unique (i : ι) (s t : Block L h) (hst : s ≠ t) :
    Disjoint (paste Z g a s i) (paste Z g a t i) := by
  rw [Set.disjoint_left]
  intro p hs ht
  have hz (u : Block L h) (h : g p i = some u ∨ a i p = some u) : Z i p = none :=
    h.elim (fun h ↦ (F.took h).1.2) (fun h ↦ ((A.row i).allowed p u h).1.1.2)
  have hg (u : Block L h) (h : a i p = some u) : g p i = none :=
    ((A.row i).allowed p u h).1.2
  rcases hs with hs|hs
  · rcases ht with ht|ht
    · exact hst (Option.some.inj (hs.symm.trans ht))
    simpa [hs] using hz t ht
  rcases ht with ht|ht
  · simpa [ht] using hz s hs
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · exact hst (Option.some.inj (hs.symm.trans ht))
  · simpa [hs] using hg t ht
  · simpa [ht] using hg s hs
  exact hst (Option.some.inj (hs.symm.trans ht))

include H F A in
lemma special (i : ι) (s : Block L h) (hs : s ∉ X.passive i) :
    paste Z g a s i = placed B Z i s := by
  ext p
  constructor
  · rintro (hz|hg|ha)
    · exact ⟨(H.allowed i p s hz).1,hz⟩
    · exact (hs (F.took hg).2.1).elim
    exact (hs ((A.row i).allowed p s ha).2.1).elim
  exact fun h ↦ .inl h.2

include H F A in
lemma count (s : Block L h) (i : ι) : (paste Z g a s i).ncard = X.size s := by
  by_cases hs : s ∈ X.passive i
  · have he : paste Z g a s i = claim g i s ∪ {p | a i p = some s} := by
      ext p
      exact ⟨fun h ↦ h.elim (fun hz ↦ ((H.allowed i p s hz).2.1 hs).elim) id,Or.inr⟩
    have hd : Disjoint (claim g i s) {p | a i p = some s} := by
      rw [Set.disjoint_left]
      intro p hp ha
      have hg : g p i = none := ((A.row i).allowed p s ha).1.2
      change g p i = some s at hp
      simp [hp] at hg
    rw [he,Set.ncard_union_eq hd,(A.row i).quota,A.filled i s hs]
  rw [special H F A i s hs,H.count i s hs]

include H in
lemma special_flexible {i : ι} {p : β} {s : Block L h} (hp : p ∉ X.W)
    (hz : Z i p = some s) : flexible X Y.S p s := by
  rcases (H.allowed i p s hz).2.2 with hf|⟨_,hu⟩
  · exact hf
  have hd : p ∈ X.D i := hu.resolve_right fun h ↦ hp h.2
  have hl : p ∉ heavy B n k := fun h ↦ hp (X.flats.heavy_reserve i ⟨hd,h⟩)
  exact ⟨⟨fun h ↦ hl (X.ultra_heavy h),hp⟩,by rw [Y.small p hl]; trivial⟩

include H F A in
lemma fixed (p : β) (hp : p ∉ X.W) (s : Block L h) (hf : ¬ flexible X Y.S p s) :
    freq (paste Z g a s) p = Y.q p s := by
  have he : {i | p ∈ paste Z g a s i} = {i | g p i = some s} := by
    ext i
    constructor
    · rintro (hz|hg|ha)
      · exact (hf (special_flexible H hp hz)).elim
      · exact hg
      exact (hf ((A.row i).allowed p s ha).2.2).elim
    exact fun h ↦ .inr (.inl h)
  rw [freq,he,F.count hp]

include H F A in
lemma sparse (p : β) (s : Block L h) (hf : flexible X Y.S p s) :
    10^6 * freq (paste Z g a s) p ≤ X.size s := by
  have he : {i | p ∈ paste Z g a s i} ⊆
      {i | p ∈ placed B Z i s} ∪ {i | a i p = some s} := by
    rintro i (hz|hg|ha)
    · exact .inl ⟨(H.allowed i p s hz).1,hz⟩
    · exact ((F.took hg).2.2 hf).elim
    exact .inr ha
  have hh := (Set.ncard_le_ncard he).trans (Set.ncard_union_le _ _)
  have hz := H.light p hf.1.2 s
  have ha := A.light p s
  unfold freq at *
  change 10^7 * {i | p ∈ placed B Z i s}.ncard ≤ X.size s at hz
  omega

include A in
lemma room (i : ι) (s : Block L h) (hs : s ∈ X.passive i) :
    X.size s ≤ L^20 * {p ∈ paste Z g a s i | flexible X Y.S p s}.ncard := by
  have he : {p | a i p = some s} ⊆ {p ∈ paste Z g a s i | flexible X Y.S p s} :=
    fun p ha ↦ ⟨.inr (.inr ha),((A.row i).allowed p s ha).2.2⟩
  apply (A.room i s hs).trans
  rw [← (A.row i).quota]
  exact Nat.mul_le_mul_left _ (Set.ncard_le_ncard he)

end Rota.Full.Pass

namespace Rota.Full
open Set Girth

theorem completed {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
    {X : Config M B n d L h k m} {Y : Template X} {Z : Action β ι L h}
    (H : Special X Y Z) (D : Delivery X Y Z) : ∃ T, Completed X Y Z T := by
  obtain ⟨g,F⟩ := Pass.first H D
  obtain ⟨a,A⟩ := Pass.settle H F
  exact ⟨Pass.paste Z g a,Pass.source H F A,Pass.unique F A,Pass.count H F A,
    Pass.special H F A,Pass.fixed H F A,Pass.sparse H F A,Pass.room A⟩

end Rota.Full
