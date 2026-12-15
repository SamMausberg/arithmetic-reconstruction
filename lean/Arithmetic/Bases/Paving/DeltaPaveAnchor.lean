import Arithmetic.Bases.Paving.DeltaPaveOptions

/-! The first two counting tests. Recover a unique candidate even after a single move. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave
variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}
variable {P : Set (Fin n)}

lemma Small.mono (h : Small B n F) (hs : G ⊆ F) : Small B n G := by
  refine (Nat.mul_le_mul_left _ ?_).trans h
  exact Finset.sum_le_sum fun i _ ↦ ncard_le_ncard (inter_subset_inter_right _ hs)

namespace Seed
variable (D : Seed R B n) (X : Input R B n) (Z : Light B n)
include X Z

lemma anchors (hP : P.ncard ≤ 2) (hj : j ∉ P) (b : ℕ) (hb : n/10 ≤ b)
    (W : (ι → Fin n → α) → Set α → Prop) (hw : Stable P W)
    (hsmall : ∀ A ∈ D.space, ∀ F, W A F → Small B n F)
    (huniq : ∀ A ∈ D.space, ∀ F G, W A F → W A G →
      b ≤ (column A j ∩ F).ncard → b ≤ (column A j ∩ G).ncard → F = G)
    {Test : (ι → Fin n → α) → Prop}
    (hTest : ∀ A ∈ D.space, Test A →
      ∃ F, W A F ∧ b + n/10 ≤ (column A j ∩ F).ncard) : Scarce n D.space Test := by
  let E (q : ℕ) (A : ι → Fin n → α) :=
    ∃ F, W A F ∧ b + q ≤ (column A j ∩ F).ncard
  have h₀ : ∀ A, E 0 A → ∃ F, W A F ∧ b ≤ (column A j ∩ F).ncard := fun _ h ↦ h
  choose! M hM using h₀
  have hs (A : ι → Fin n → α) (hA : A ∈ D.space)
      (F : Set α) (hF : W A F) (hh : b ≤ (column A j ∩ F).ncard) : M A = F := by
    obtain ⟨hm,ht⟩ := hM A ⟨F,hF,hh⟩
    exact huniq A hA _ _ hm hF ht hh
  have he (A : ι → Fin n → α) (hA : A ∈ D.space) (q : ℕ) (hq : E q A) :
      W A (M A) ∧ b + q ≤ (column A j ∩ M A).ncard := by
    obtain ⟨F,hF,hh⟩ := hq
    rw [hs A hA F hF (by omega)]
    exact ⟨hF,hh⟩
  apply pressure E hTest
  intro q _
  refine transport (turn j) (turn_back _) (fun A ↦ D.options A P j {i | A i j ∈ M A})
    (fun A ↦ cells A (M A)) (n^2) 16 (by have := X.pos; positivity) ?_ ?_ ?_
  · rintro A ⟨hA,hq⟩
    apply (D.options_card X Z hA hP j _).1
    rw [hA.1.col_hits]
    exact hb.trans ((Nat.le_add_right _ _).trans (he A hA _ hq).2)
  · rintro A ⟨hA,hq⟩
    rw [hA.1.cells]
    exact (Nat.mul_le_mul_right _ (by decide : 16 * 2^26 ≤ 10^12)).trans
      (hsmall A hA _ (he A hA _ hq).1)
  rintro A ⟨hA,hq⟩ v ⟨hi,hv,hok⟩
  obtain ⟨hm,hl⟩ := he A hA _ hq
  have ht := D.mem_turn hA hok
  have hh : W (turn j v A) (M A) := by rw [hw.turn_eq hj hv]; exact hm
  have he' := turn_loss A j v (M A)
  have hb' : b+q ≤ (column (turn j v A) j ∩ M A).ncard := by omega
  refine ⟨⟨ht,M A,hh,hb'⟩,?_⟩
  change turn j v A v.1 v.2 ∈ M (turn j v A)
  rw [turn_dst,hs _ ht _ hh (by omega)]
  exact hi

lemma hits (hP : P.ncard ≤ 2) (hj : j ∉ P)
    (W : (ι → Fin n → α) → Set α) (hw : Stable P W)
    (hsmall : ∀ A ∈ D.space, Small B n (W A)) :
    Scarce n D.space (fun A ↦ 2*(n/10) ≤ (column A j ∩ W A).ncard) := by
  refine D.anchors X Z hP hj (n/10) le_rfl (fun A F ↦ F = W A) ?_ ?_ ?_ ?_
  · intro A A' h
    dsimp
    rw [hw A A' h]
  · rintro A hA _ rfl
    exact hsmall A hA
  · rintro A _ _ _ rfl rfl _ _
    rfl
  intro A _ h
  exact ⟨W A,rfl,by omega⟩

end Seed

lemma Input.anchor_unique (X : Input R B n) (hA : Proper B A)
    (hs : 2*(n/10) ≤ S.ncard) (hf : Wall R n F) (hg : Wall R n G)
    (hsf : S ⊆ F) (hsg : S ⊆ G)
    (htf : n-1-n/10 ≤ (column A j ∩ (F \ S)).ncard)
    (htg : n-1-n/10 ≤ (column A j ∩ (G \ S)).ncard) : F = G := by
  let U := column A j ∩ (F \ S)
  let V := column A j ∩ (G \ S)
  have ht : S ∪ (U ∩ V) ⊆ F ∩ G := by
    rintro x (h|⟨hu,hv⟩)
    · exact ⟨hsf h,hsg h⟩
    exact ⟨hu.2.1,hv.2.1⟩
  have hh := ncard_le_ncard ht
  rw [ncard_union_eq (disjoint_left.mpr (fun _ h hv ↦ hv.1.2.2 h))] at hh
  have hu := ncard_le_ncard (show U ∪ V ⊆ column A j from union_subset
    inter_subset_left inter_subset_left)
  have := ncard_union_add_ncard_inter U V
  have := X.card_col hA j
  change n-1-n/10 ≤ U.ncard at htf
  change n-1-n/10 ≤ V.ncard at htg
  exact X.unique hf hg (by omega)

def Near (R : Rank α) (B : ι → Set α) (A : ι → Fin n → α) (j : Fin n) (S : Set α) : Prop :=
  2*(n/10) ≤ S.ncard ∧ Small B n (hyper R A j) ∧ S ⊆ hyper R A j \ column A j

lemma Seed.near (D : Seed R B n) (X : Input R B n) (Z : Light B n)
    (hP : P.ncard ≤ 2) (hj : j ∉ P)
    (W : (ι → Fin n → α) → Set α) (hw : Stable P W) :
    Scarce n D.space (fun A ↦ Near R B A j (W A)) := by
  let T := fun (A : ι → Fin n → α) (F : Set α) ↦
    2*(n/10) ≤ (W A).ncard ∧ ∃ G, Wall R n G ∧ Small B n G ∧ W A ⊆ G ∧ F = G \ W A
  refine D.anchors X Z hP hj (n-1-n/10) (by have := Z.big; omega) T ?_ ?_ ?_ ?_
  · intro A A' h
    dsimp [T]
    rw [hw A A' h]
  · rintro A _ _ ⟨_,G,_,hg,_,rfl⟩
    exact hg.mono diff_subset
  · rintro A hA _ _ ⟨hs,F,hf,_,hsf,rfl⟩ ⟨_,G,hg,_,hsg,rfl⟩ htf htg
    rw [X.anchor_unique hA.1 hs hf hg hsf hsg htf htg]
  rintro A hA ⟨hs,hg,ht⟩
  obtain ⟨hsg,hd⟩ := subset_diff.mp ht
  refine ⟨_,⟨hs,_,X.wall hA.1 j,hg,hsg,rfl⟩,?_⟩
  rw [inter_eq_left.mpr (subset_diff.mpr ⟨col_sub _ _ _,hd.symm⟩)]
  have := X.card_col hA.1 j
  have := Z.big
  omega

end Rota.Delta.Pave
