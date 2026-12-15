import Arithmetic.Bases.Exchanges.RotaTreeStep

/-!
# Calling the two subplans
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype ι]

def Execute (M : Matroid α) (c : α → ι) (P : ι → ι → Prop) (X : ι → ι → α)
    (S : Set ι) (j : ι) (o : Option ι) (E : Set ι) : Prop :=
  j ∈ S → E ⊆ S → ∀ (Y : ι → ι → α) (T : Set ι),
    Layout c Y → fixes X P Y → (∀ l ∈ E, ∀ r, Y r l = X r l) →
    ¬ M.IsBase (col Y j) → Anchor M X Y j → (∀ k ∈ T, ¬ active M Y j k) →
    request M X P j o → Aim M Y j T (screen M X j o) →
    ∃ U, Safe c P S (insert j E) Y U ∧ Win M Y U j T

lemma Execute.ask (h : Execute M c P X S j (some i) A)
    (hj : j ∈ S) (hA : A ⊆ S)
    (hY : Layout c Y) (hx : fixes X P Y) (hfr : ∀ l ∈ A, ∀ r, Y r l = X r l)
    (hd : ¬ M.IsBase (col Y j)) (hc : Anchor M X Y j)
    (ht : ∀ k ∈ T, ¬ active M Y j k) (hp : ¬ P i j) :
    ∃ Z, Safe c P S (insert j A) Y Z ∧ Win M Y Z j (insert i T) := by
  by_cases ha : active M Y j i
  · exact ⟨Y,Safe.id hY _ _ _,Win.already ha T⟩
  obtain ⟨ha₀,hs⟩ := hc i ha
  refine h hj hA Y (insert i T) hY hx hfr hd hc ?_ ⟨hp,ha₀⟩ (Or.inr ⟨i,Or.inl rfl,hs⟩)
  rintro k (rfl | hk)
  · exact ha
  exact ht k hk

lemma Execute.recover (h : Execute M c P X S l (some i) B)
    (hl : l ∈ S) (hB : B ⊆ S) (hjB : j ∉ B) (hlB : l ∉ B)
    (hZ : Layout c Z) (hx : fixes X P Z) (hfr : ∀ b ∈ B, ∀ r, Z r b = X r b)
    (horig : ∀ r, Z r l = X r l) (hp : ¬ P i j) (hp' : ¬ P i l)
    (hloss : Loss M Z (turn Z i j l) l i) :
    ∃ U, Safe c P S (insert l B) (turn Z i j l) U ∧ score M (turn Z i j l) < score M U := by
  let Y := turn Z i j l
  have hfr' : ∀ b ∈ B, ∀ r, Y r b = X r b := by
    intro b hb r
    have hbj : b ≠ j := by rintro rfl; contradiction
    have hbl : b ≠ l := by rintro rfl; contradiction
    exact (turn_other hbj hbl).trans (hfr b hb r)
  have hanch : Anchor M X Y l := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := hloss.anchored k hk
    exact ⟨fun ha => h₁ ((same_active horig).mpr ha), h₂.trans (same_face horig).subset⟩
  have hr : request M X P l (some i) :=
    ⟨hp',fun ha => hloss.essential ((same_active horig).mpr ha)⟩
  have hg : Aim M Y l ∅ (screen M X l (some i)) :=
    Or.inl (hloss.span.trans (same_face horig)).subset
  obtain ⟨U,hU,hw⟩ := h hl hB Y ∅ (turn_layout hZ _ _ _) (turn_fixes hx hp hp') hfr'
    hloss.defect hanch (fun _ h => h.elim) hr hg
  exact ⟨U,hU,hw.empty⟩

omit [Fintype ι] in
lemma Safe.fresh_right (h : Safe c P S (insert j A) Y Z)
    (hsub : insert l (A ∪ B) ⊆ S) (hjl : l ≠ j) (hja : l ∉ A) (hjb : j ∉ B)
    (hd : Disjoint A B) (hf : ∀ l' ∈ insert l (A ∪ B), ∀ r, Y r l' = X r l') :
    ∀ l' ∈ insert l B, ∀ r, Z r l' = X r l' := by
  have h₁ : insert l B ⊆ insert l (A ∪ B) := Set.insert_subset_insert Set.subset_union_right
  intro l' hl' r
  have hv : l' ∉ insert j A := by
    rcases hl' with rfl|hl'
    · exact fun he => he.elim hjl hja
    exact fun he => he.elim (fun e => hjb (e ▸ hl')) (fun ha => Set.disjoint_left.mp hd ha hl')
  exact (h.keep l' (hsub (h₁ hl')) hv r).trans (hf l' (h₁ hl') r)

end Rota.Girth.Pivot
