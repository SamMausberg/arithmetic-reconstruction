import Arithmetic.Bases.Layers.DeltaLayer

/-! Natural-valued rank lemmas for an arbitrary finite-rank ambient matroid. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

def dim {α : Type*} (M : Matroid α) (S : Set α) : ℕ := (M.eRk S).toNat

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}

lemma dim_cast (M : Matroid α) [M.RankFinite] (S : Set α) : (dim M S : ℕ∞) = M.eRk S :=
  ENat.coe_toNat (M.isRkFinite_set S).eRk_lt_top.ne

lemma ground_cast (M : Matroid α) [M.RankFinite] : (dim M M.E : ℕ∞) = M.eRank :=
  (dim_cast _ _).trans M.eRk_ground

lemma dim_mono (M : Matroid α) [M.RankFinite] : Monotone (dim M) :=
  fun _ _ h ↦ ENat.toNat_le_toNat (M.eRk_mono h) (M.isRkFinite_set _).eRk_lt_top.ne

lemma dim_max (M : Matroid α) [M.RankFinite] (S : Set α) : dim M S ≤ dim M M.E :=
  ENat.toNat_le_toNat ((M.eRk_le_eRank _).trans_eq M.eRk_ground.symm)
    (M.isRkFinite_set _).eRk_lt_top.ne

lemma dim_cap (M : Matroid α) [M.RankFinite] (hs : S.Finite) : dim M S ≤ S.ncard := by
  apply ENat.coe_le_coe.mp
  rw [dim_cast,hs.cast_ncard_eq]
  exact M.eRk_le_encard _

lemma dim_indep (h : M.Indep S) : dim M S = S.ncard := by
  apply ENat.coe_inj.mp
  rw [dim_cast,h.finite.cast_ncard_eq,h.eRk_eq_encard]

lemma dim_base (h : M.IsBase S) : S.ncard = dim M M.E := by
  apply ENat.coe_inj.mp
  rw [ground_cast,h.finite.cast_ncard_eq,h.encard_eq_eRank]

lemma base_of_dim (hs : S.Finite) (hd : dim M S = dim M M.E) (hc : S.ncard ≤ dim M M.E) :
    M.IsBase S := by
  have he : dim M S = S.ncard := le_antisymm (dim_cap M hs) (hc.trans hd.ge)
  have hi : M.Indep S :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hs).mpr
      (by rw [← dim_cast,he,hs.cast_ncard_eq])
  exact hi.isBase_of_eRk_ge hs (by rw [← ground_cast,← dim_cast,hd])

lemma dim_sub (M : Matroid α) [M.RankFinite] (S T : Set α) :
    dim M (S ∩ T) + dim M (S ∪ T) ≤ dim M S + dim M T := by
  apply ENat.coe_le_coe.mp
  simp only [Nat.cast_add,dim_cast]
  exact M.eRk_inter_add_eRk_union_le _ _

lemma dim_union (M : Matroid α) [M.RankFinite] (S T : Set α) :
    dim M (S ∪ T) ≤ dim M S + dim M T :=
  (Nat.le_add_left _ _).trans (dim_sub M S T)

lemma dim_closure (M : Matroid α) (S : Set α) : dim M (M.closure S) = dim M S := by
  rw [dim,M.eRk_closure_eq]
  rfl

lemma dim_insert (h : x ∈ M.E \ M.closure S) : dim M (insert x S) = dim M S + 1 := by
  apply ENat.coe_inj.mp
  rw [dim_cast,Nat.cast_add,dim_cast,Nat.cast_one,Matroid.eRk_insert_eq_add_one h]

lemma closure_of_dim (he : T ⊆ M.E) (hd : dim M (S ∪ T) ≤ dim M S) :
    T ⊆ M.closure S := by
  intro x hx
  by_contra hn
  have ht := dim_mono M (insert_subset (.inr hx) (show S ⊆ S ∪ T from subset_union_left))
  rw [dim_insert (show x ∈ M.E \ M.closure S from ⟨he hx,hn⟩)] at ht
  omega

lemma dim_of_closure (h : T ⊆ M.closure S) (he : S ⊆ M.E) :
    dim M (S ∪ T) = dim M S :=
  le_antisymm ((dim_mono M (union_subset (M.subset_closure _ he) h)).trans_eq
    (dim_closure _ _)) (dim_mono M subset_union_left)

lemma dim_eq_join (h : X ⊆ Y) (he : dim M X = dim M Y) (T : Set α) :
    dim M (X ∪ T) = dim M (Y ∪ T) := by
  refine le_antisymm (dim_mono _ (union_subset_union_left _ h)) ?_
  have hs := dim_sub M Y (X ∪ T)
  rw [← union_assoc,union_eq_self_of_subset_right h] at hs
  have := dim_mono M (show X ⊆ Y ∩ (X ∪ T) from subset_inter h subset_union_left)
  omega

lemma telescope (f : ℕ → ℕ) (m : ℕ) :
    (∑ t : Fin m, f (t.val + 1)) + f 0 = (∑ t : Fin m, f t.val) + f m := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k+1)),Fin.sum_univ_eq_sum_range f]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    omega

lemma telescope_eq (f : ℕ → ℕ) {g : Fin m → ℕ}
    (he : ∀ t : Fin m, f (t.val+1) = f t.val + g t) :
    f m = f 0 + ∑ t, g t := by
  have hh := telescope f m
  simp_rw [he] at hh
  rw [Finset.sum_add_distrib] at hh
  omega

lemma telescope_le (f : ℕ → ℕ) {g : Fin m → ℕ}
    (he : ∀ t : Fin m, f (t.val+1) ≤ f t.val + g t) :
    f m ≤ f 0 + ∑ t, g t := by
  have hh := telescope f m
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ he i
  rw [Finset.sum_add_distrib] at ht
  omega

lemma telescope_ge (f : ℕ → ℕ) {g : Fin m → ℕ}
    (he : ∀ t : Fin m, f t.val + g t ≤ f (t.val+1)) :
    f 0 + (∑ t, g t) ≤ f m := by
  have hh := telescope f m
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ he i
  rw [Finset.sum_add_distrib] at ht
  omega

end Rota.Delta.Layer
