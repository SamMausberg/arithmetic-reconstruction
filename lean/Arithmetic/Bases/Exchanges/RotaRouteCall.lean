import Arithmetic.Bases.Exchanges.RotaRouteSpec

/-!
# Recursion at a column with two changed positions
-/
noncomputable section
namespace Rota.Girth.Four
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l m m' r s t : ι} {S A B C D T E : Set ι} {H : Set α} {o : Option ι}
    {L : ι → Option ι → Set (ι × ι)} {R : Routes ι} {Good : (ι → ι → α) → Prop}

variable [Fintype ι]

def Agree (Y X : ι → ι → α) (A : Set ι) : Prop := ∀ l ∈ A, ∀ k, Y k l = X k l

def Execute (M : Matroid α) (c : α → ι) (P : ι → ι → Prop) (Good : (ι → ι → α) → Prop)
    (X : ι → ι → α) (S : Set ι) (j : ι) (o : Option ι) (r t : ι) (E : Set ι) : Prop :=
  j ∈ S → E ⊆ S → ∀ (Y : ι → ι → α) (T : Set ι),
    Layout c Y → Good Y → fixes X P Y → Agree Y X E →
    ¬ M.IsBase (col Y j) → Entry M X Y j r t → (∀ k ∈ T, ¬ active M Y j k) →
    (∀ k ∈ T, Y k j = X k j) → request M X P j o → Aim M Y j T (screen M X j o) →
    ∃ U, Safe c P S (insert j E) Y U ∧ Good U ∧ Win4 M Y U j T

lemma Win4.split (h : Win4 M Y Z j (insert i T)) : Win4 M Y Z j T ∨
    (score M Y = score M Z ∧ M.closure (col Z j) = M.closure (col Y j) ∧
      active M Z j i ∧ ∀ k ∈ T, ¬ active M Z j k ∧ face M Z j k ⊆ face M Y j k) :=
  h.1.split.imp (fun hw => ⟨hw,fun he k hk => h.2 he k (Or.inr hk)⟩) id

lemma Win4.prefix (h : Win4 M Z U j T) (hs : score M Y = score M Z)
    (he : M.closure (col Z j) = M.closure (col Y j))
    (hf : ∀ k ∈ T, ¬ active M Z j k ∧ face M Z j k ⊆ face M Y j k)
    (hv : ∀ k ∈ T, Z k j = Y k j) : Win4 M Y U j T :=
  ⟨h.1.prefix hs he hf,fun eq k hk => (h.2 (hs.symm.trans eq) k hk).trans (hv k hk)⟩

lemma Execute.ask (h : Execute M c P Good X S j (some i) r t A)
    (hj : j ∈ S) (hA : A ⊆ S) (hir : i ≠ r) (hit : i ≠ t)
    (hY : Layout c Y) (hy : Good Y) (hx : fixes X P Y) (hfr : Agree Y X A)
    (hd : ¬ M.IsBase (col Y j)) (hc : Entry M X Y j r t)
    (ht : ∀ k ∈ T, ¬ active M Y j k) (hv : ∀ k ∈ T, Y k j = X k j) (hp : ¬ P i j) :
    ∃ Z, Safe c P S (insert j A) Y Z ∧ Good Z ∧ Win4 M Y Z j (insert i T) := by
  by_cases ha : active M Y j i
  · exact ⟨Y,Safe.id hY _ _ _,hy,Win.already ha T,fun _ _ _ => rfl⟩
  obtain ⟨ha₀,hs⟩ := hc.anchor i hir hit ha
  refine h hj hA Y (insert i T) hY hy hx hfr hd hc ?_ ?_ ⟨hp,ha₀⟩ (Or.inr ⟨i,Or.inl rfl,hs⟩)
  · rintro k (rfl | hk)
    · exact ha
    exact ht k hk
  rintro k (rfl | hk)
  · exact hc.same _ hir hit
  exact hv k hk

/-- A promised recovery can be applied after any changes off its footprint. -/
def Repay (M : Matroid α) (c : α → ι) (P : ι → ι → Prop) (Good : (ι → ι → α) → Prop)
    (X Z : ι → ι → α) (S A : Set ι) (q : ℕ) : Prop :=
  ∀ U, Layout c U → Good U → fixes X P U → Agree U Z A →
    ∃ V, Safe c P S A U V ∧ Good V ∧ score M U + q ≤ score M V

lemma Execute.repay (h : Execute M c P Good X S l (some i) i s B)
    (hl : l ∈ S) (hB : B ⊆ S) (hfr : Agree Z X B)
    (hd : Debt M P X Y Z l i s) :
    Repay M c P Good X Z S (insert l B) (rk M (col Y l) - rk M (col Z l)) := by
  intro U hu hg hx hq
  rcases lt_or_ge (rk M (col Z l)) (rk M (col Y l)) with hlt|hle
  · obtain ⟨hm,hd,hc,hr,hs⟩ := hd.loss hlt
    have he := hq l (Or.inl rfl)
    have hc' : Entry M X U l i s := by
      refine ⟨fun k h₁ h₂ => (he k).trans (hc.same k h₁ h₂),fun k h₁ h₂ ha => ?_⟩
      rw [same_face he]
      exact hc.anchor k h₁ h₂ (fun hv => ha ((same_active he).mpr hv))
    obtain ⟨V,hV,hg',hw⟩ := h hl hB U ∅ hu hg hx
      (fun b hb k => (hq b (Or.inr hb) k).trans (hfr b hb k))
      (by rwa [same_col he]) hc' (by simp) (by simp) hr (Or.inl (by rwa [same_col he]))
    exact ⟨V,hV,hg',by have := hw.1.empty; omega⟩
  exact ⟨U,Safe.id hu _ _ _,hg,by rw [Nat.sub_eq_zero_of_le hle,Nat.add_zero]⟩

lemma Repay.merge {a b : ℕ} (h : Repay M c P Good X Z S A a)
    (h' : Repay M c P Good X Z S B b) (hB : B ⊆ S) (hd : Disjoint A B) :
    Repay M c P Good X Z S (A ∪ B) (a+b) := by
  intro U hu hg hx hq
  obtain ⟨V,hV,hg',hs⟩ := h U hu hg hx (fun l hl => hq l (Or.inl hl))
  have he : Agree V Z B := fun l hl k =>
    (hV.keep l (hB hl) (fun ha => Set.disjoint_left.mp hd ha hl) k).trans (hq l (Or.inr hl) k)
  obtain ⟨W,hW,hg'',hs'⟩ := h' V hV.layout hg' (fixes_chain hx hV.fixed) he
  exact ⟨W,hV.then_do hW Set.subset_union_left Set.subset_union_right,hg'',by omega⟩

end Rota.Girth.Four
