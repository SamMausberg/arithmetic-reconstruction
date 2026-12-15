import Arithmetic.Bases.Layers.DeltaLayerPrefix
import Arithmetic.Bases.Layers.DeltaLayerPrivate

/-! Convert simultaneous obstructions into lower bounds on each rank increment. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

/-- Every rank loss at a layer is witnessed by actual active points in that layer. -/
def Detect {α : Type*} {m : ℕ} (M : Matroid α) (F : ℕ → Set α) (t : Fin m)
    (Z : Set α) : Prop :=
  ∀ S ⊆ M.E, ∃ T ⊆ Z, T.Finite ∧ T ⊆ M.closure (F t.val ∪ S) ∧
    dim M (F (t.val+1)) + dim M (F t.val ∪ S)
      ≤ dim M (F (t.val+1) ∪ S) + dim M (F t.val ∪ T)

/-- Modularity of the next level relative to the preceding level. -/
def Modular {α : Type*} {m : ℕ} (M : Matroid α) (F : ℕ → Set α) (t : Fin m) : Prop :=
  ∀ S ⊆ M.E, dim M (F (t.val+1)) + dim M (F t.val ∪ S) =
    dim M (F (t.val+1) ∪ S) + dim M (F (t.val+1) ∩ M.closure (F t.val ∪ S))

structure Tested {α β : Type*} {m d : ℕ} (M : Matroid α) (F : ℕ → Set α) (t : Fin m)
    (Z : Set α) (c : α → β) (W : Set β) (P : Fin d → Set α) (V : Fin d → Set β) : Prop where
  gap : ∀ j, Gap M F (P j) t
  trace : ∀ j, ∀ x ∈ Z, x ∈ M.closure (P j) ↔ c x ∈ V j
  good : Good V univ
  normal : Normal V
  classes : ∀ j, V j ⊆ W

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable {W : Set β} {Z : Set α} {d : ℕ} {P : Fin d → Set α}
    {V : Fin d → Set β} {J : Set (Fin d)}

omit [M.RankFinite] in
lemma Geometry.modular_top (g : Geometry M F r U c u) (ht : t.val+1 = m) : Modular M F t := by
  intro S hS
  rw [ht,g.top,union_eq_self_of_subset_right hS,inter_eq_self_of_subset_right
    (M.closure_subset_ground _),dim_closure]

lemma Modular.detect (hm : Modular M F t)
    (ha : F (t.val+1) \ M.closure (F t.val) ⊆ Z) : Detect M F t Z := by
  intro S hS
  obtain ⟨I,hi⟩ := M.exists_isBasis' (F (t.val+1) ∩ M.closure (F t.val ∪ S))
  have hf := (M.isRkFinite_set _).finite_of_isBasis' hi
  refine ⟨I \ M.closure (F t.val),fun _ hx ↦ ha ⟨(hi.subset hx.1).1,hx.2⟩,hf.diff,
    fun _ hx ↦ (hi.subset hx.1).2,?_⟩
  rw [hm _ hS]
  refine Nat.add_le_add_left ?_ _
  have hh : dim M I = dim M (F (t.val+1) ∩ M.closure (F t.val ∪ S)) :=
    congrArg ENat.toNat hi.eRk_eq_eRk
  rw [← hh]
  let X := F t.val ∪ I \ M.closure (F t.val)
  have hs : I ⊆ M.closure X := by
    intro x hx
    by_cases h : x ∈ M.closure (F t.val)
    · exact M.closure_mono subset_union_left h
    have he : x ∈ M.E := M.closure_subset_ground _ (hi.subset hx).2
    by_contra hn
    have h' : x ∈ X := .inr ⟨hx,h⟩
    have hh := dim_insert (show x ∈ M.E \ M.closure X from ⟨he,hn⟩)
    rw [insert_eq_of_mem h'] at hh
    omega
  exact (dim_mono M hs).trans_eq (dim_closure _ _)

lemma Tested.one (h : Tested M F t Z c W P V) (hu : S ⊆ M.E)
    (hf : F (t.val+1) ⊆ M.E) (hmono : F t.val ⊆ F (t.val+1))
    (j : Fin d) (hs : S ⊆ M.closure (P j)) :
    dim M (F t.val ∪ S) < dim M (F (t.val+1) ∪ S) := by
  by_contra! hb
  have hc : (F (t.val+1) ∪ S) ⊆ M.closure (F t.val ∪ S) :=
    closure_of_dim (union_subset hf hu) (by
      rw [union_eq_self_of_subset_left (union_subset_union_left _ hmono)]
      exact hb)
  exact (h.gap j).upper (subset_union_left.trans
    (hc.trans (Matroid.closure_subset_closure_of_subset_closure
      (union_subset (h.gap j).lower hs))))

lemma Geometry.private_bound {J : Set (Fin d)} {S : Set α} (g : Geometry M F r U c u)
    (h : Tested M F t (part (u ∘ c) U t) c W P V)
    (hw : W.Finite) (hs : W ⊆ c '' part (u ∘ c) U t)
    (hn : Narrow d W.ncard) (hu : S ⊆ M.E)
    (hb : ∀ j ∈ J, S ⊆ M.closure (P j)) :
    dim M (F t.val ∪ S) + J.ncard ≤ dim M (F (t.val+1) ∪ S) := by
  have hm : F t.val ⊆ F (t.val+1) := g.monotone (Nat.le_succ _)
  have hf := g.ground t.isLt
  rcases J.eq_empty_or_nonempty with rfl|hj
  · rw [ncard_empty,add_zero]
    exact dim_mono M (union_subset_union_left _ hm)
  by_cases hk : J.ncard < 2
  · obtain ⟨j,hj⟩ := hj
    have := h.one hu hf hm j (hb _ hj)
    omega
  obtain ⟨j,hj,y,hy,ho,ha⟩ := private_label hw h.normal h.good
    (fun j (_ : j ∈ J) ↦ h.classes j) hn (Nat.le_of_not_gt hk)
  obtain ⟨x,hx,rfl⟩ := hs hy
  have hnot : x ∉ M.closure (F t.val ∪ S) := fun hh ↦
    ho ((h.trace j x hx).mp (Matroid.closure_subset_closure_of_subset_closure
      (union_subset (h.gap j).lower (hb j hj)) hh))
  have hE := g.used hx.1
  have hrem : ∀ k ∈ J \ {j}, insert x S ⊆ M.closure (P k) :=
    fun k hh ↦ insert_subset ((h.trace k x hx).mpr (ha k hh.1 hh.2)) (hb k hh.1)
  have ih := g.private_bound h hw hs hn (insert_subset hE hu) hrem
  rw [union_insert,union_insert,insert_eq_of_mem
    (show x ∈ F (t.val+1) ∪ S from .inl (g.active _ hx).1),
    dim_insert (show x ∈ M.E \ M.closure (F t.val ∪ S) from ⟨hE,hnot⟩)] at ih
  have := ncard_diff_singleton_add_one hj
  omega
termination_by J.ncard
decreasing_by exact ncard_lt_ncard (diff_singleton_ssubset.mpr hj)

lemma Geometry.detect_bound {P : Fin (r t) → Set α} {V : Fin (r t) → Set β}
    {J : Set (Fin (r t))} (g : Geometry M F r U c u)
    (h : Tested M F t (part (u ∘ c) U t) c W P V)
    (hd : Detect M F t (part (u ∘ c) U t)) (hu : S ⊆ M.E)
    (hb : ∀ j ∈ J, S ⊆ M.closure (P j)) :
    dim M (F t.val ∪ S) + J.ncard ≤ dim M (F (t.val+1) ∪ S) := by
  rcases J.eq_empty_or_nonempty with rfl|hj
  · rw [ncard_empty,add_zero]
    exact dim_mono M (union_subset_union_left _ (g.monotone (Nat.le_succ _)))
  obtain ⟨T,ht,hf,hc,hh⟩ := hd S hu
  have he : c '' T ⊆ core V J := by
    rintro _ ⟨x,hx,rfl⟩ j hj
    exact (h.trace j x (ht hx)).mp (Matroid.closure_subset_closure_of_subset_closure
      (union_subset (h.gap j).lower (hb j hj)) (hc hx))
  have := ncard_le_ncard he (h.normal.finite hj)
  have := h.good J (subset_univ _) hj
  rw [g.step,g.uniform _ _ ht hf] at hh
  omega

end Rota.Delta.Layer
