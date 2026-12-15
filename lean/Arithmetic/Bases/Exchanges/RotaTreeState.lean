import Arithmetic.Bases.Exchanges.RotaTree
import Arithmetic.Bases.Exchanges.RotaTreeSparseSpec

/-!
# Requests on a fixed reference array

The state records the rows of the caller waiting to become redundant.
The frozen labels are fixed throughout. In addition, a reservation S protects
columns from every move except those of the subplan which owns them.
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

def screen (M : Matroid α) (X : ι → ι → α) (j : ι) : Option ι → Set α
  | none => M.closure (col X j)
  | some k => face M X j k

def request (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop) (j : ι) :
    Option ι → Prop
  | none => ¬ M.IsBase (col X j)
  | some k => ¬ P k j ∧ ¬ active M X j k

def flag (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop) (n : ℕ) (j : ι)
    (o : Option ι) : Prop :=
  request M X P j o ∧ ¬ Sparse n (screen M X j o)

/-- What the allocation theorem needs to supply at a branch. -/
structure Offers (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop)
    (n : ℕ) (L : ι → Option ι → Set (ι × ι)) : Prop where
  fan : Fan n (flag M X P n) L
  free : ∀ j o, flag M X P n j o → ∀ i l, (i,l) ∈ L j o →
    ¬ P i j ∧ ¬ P i l ∧ X i l ∉ screen M X j o

/-- The current column still has the coordinate bounds from its first arrival. -/
def Anchor (M : Matroid α) (X Y : ι → ι → α) (j : ι) : Prop :=
  ∀ k, ¬ active M Y j k → ¬ active M X j k ∧ face M Y j k ⊆ face M X j k

def Aim (M : Matroid α) (Y : ι → ι → α) (j : ι) (T : Set ι) (H : Set α) : Prop :=
  M.closure (col Y j) ⊆ H ∨ ∃ k ∈ T, face M Y j k ⊆ H

structure Safe (c : α → ι) (P : ι → ι → Prop) (S E : Set ι) (Y Z : ι → ι → α) : Prop where
  layout : Layout c Z
  fixed : fixes Y P Z
  keep : ∀ l ∈ S, l ∉ E → ∀ i, Z i l = Y i l

lemma Safe.id (h : Layout c Y) (P : ι → ι → Prop) (S E : Set ι) : Safe c P S E Y Y :=
  ⟨h,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

lemma Safe.weaken (h : Safe c P S A Y Z) (hab : A ⊆ B) : Safe c P S B Y Z :=
  ⟨h.layout,h.fixed,fun _ hs hb => h.keep _ hs (fun ha => hb (hab ha))⟩

lemma Safe.then_do (h : Safe c P S A Y Z) (h' : Safe c P S B Z U)
    (ha : A ⊆ E) (hb : B ⊆ E) : Safe c P S E Y U := by
  refine ⟨h'.layout, fixes_chain h.fixed h'.fixed, fun l hl he r => ?_⟩
  exact (h'.keep l hl (fun h => he (hb h)) r).trans (h.keep l hl (fun h => he (ha h)) r)

lemma safe_turn (h : Layout c Y) (hj : ¬ P i j) (hl : ¬ P i l) (S : Set ι) :
    Safe c P S {j,l} Y (turn Y i j l) :=
  ⟨turn_layout h _ _ _,turn_fixes (fun _ _ _ => rfl) hj hl,
    fun _ _ hr _ => turn_other (fun e => hr (Or.inl e)) (fun e => hr (Or.inr e))⟩

lemma same_col (h : ∀ i, Z i j = Y i j) : col Z j = col Y j := by
  unfold col
  simp_rw [h]

lemma same_face (h : ∀ i, Z i j = Y i j) : face M Z j k = face M Y j k := by
  rw [face,rest,same_col h,h]
  rfl

lemma same_active (h : ∀ i, Z i j = Y i j) : active M Z j k ↔ active M Y j k := by
  rw [active,same_face h,h]
  rfl

variable [Fintype ι]

/-- A successful return must either increase the score or activate a target
without changing the span. Until a target activates its face cannot grow. -/
def Win (M : Matroid α) (Y Z : ι → ι → α) (j : ι) (T : Set ι) : Prop :=
  score M Y < score M Z ∨
  (score M Y = score M Z ∧ M.closure (col Z j) = M.closure (col Y j) ∧
    (∃ i ∈ T, active M Z j i) ∧
    ∀ k ∈ T, ¬ active M Z j k → face M Z j k ⊆ face M Y j k)

lemma Win.empty (h : Win M Y Z j ∅) : score M Y < score M Z :=
  h.resolve_right (fun h => by simpa using h.2.2.1)

lemma Win.already (h : active M Y j i) (T : Set ι) : Win M Y Y j (insert i T) :=
  Or.inr ⟨rfl,rfl,⟨i,Or.inl rfl,h⟩,fun _ _ _ => Set.Subset.rfl⟩

lemma Win.split (h : Win M Y Z j (insert i T)) : Win M Y Z j T ∨
    (score M Y = score M Z ∧ M.closure (col Z j) = M.closure (col Y j) ∧
      active M Z j i ∧ ∀ k ∈ T, ¬ active M Z j k ∧ face M Z j k ⊆ face M Y j k) := by
  rcases h with h | ⟨hs,he,⟨k,hk,ha⟩,hf⟩
  · exact Or.inl (Or.inl h)
  by_cases hw : ∃ r ∈ T, active M Z j r
  · exact Or.inl (Or.inr ⟨hs,he,hw,fun r hr => hf r (Or.inr hr)⟩)
  push Not at hw
  rcases hk with rfl | hk
  · exact Or.inr ⟨hs,he,ha,fun r hr => ⟨hw r hr,hf r (Or.inr hr) (hw r hr)⟩⟩
  exact (hw k hk ha).elim

lemma Win.prefix (h : Win M Z U j T) (hs : score M Y = score M Z)
    (he : M.closure (col Z j) = M.closure (col Y j))
    (hf : ∀ k ∈ T, ¬ active M Z j k ∧ face M Z j k ⊆ face M Y j k) :
    Win M Y U j T := by
  rcases h with h | ⟨hs',he',ha,hf'⟩
  · exact Or.inl (hs.trans_lt h)
  exact Or.inr ⟨hs.trans hs',he'.trans he,ha,
    fun k hk hna => (hf' k hk hna).trans (hf k hk).2⟩

omit [Fintype ι] in
lemma Aim.prefix (h : Aim M Y j T H)
    (he : M.closure (col Z j) = M.closure (col Y j))
    (hf : ∀ k ∈ T, ¬ active M Z j k ∧ face M Z j k ⊆ face M Y j k) :
    Aim M Z j T H := by
  rcases h with h | ⟨k,hk,h⟩
  · exact Or.inl (he ▸ h)
  exact Or.inr ⟨k,hk,(hf k hk).2.trans h⟩

end Rota.Girth.Pivot
