import Arithmetic.Bases.Layers.DeltaLayerAmbient

/-! The rank of a column and the trace of its closure on its deficient layer. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}

lemma Geometry.bottom (g : Geometry M F r U c u) (S : Set α) :
    dim M (F 0 ∪ S) = dim M S := by
  refine le_antisymm ?_ (dim_mono _ subset_union_right)
  simpa only [g.zero,zero_add] using dim_union M (F 0) S

lemma Geometry.end_rank (g : Geometry M F r U c u) (S : Set α) :
    dim M (F m ∪ S) = dim M M.E := by
  rw [g.top]
  exact le_antisymm (dim_max _ _) (dim_mono _ subset_union_left)

lemma Geometry.cost (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite) (t : Fin m) :
    dim M (F (t.val+1) ∪ S) + min (part u (c '' S) t).ncard (r t)
      ≤ dim M (F t.val ∪ S) + r t := by
  have hsub : F t.val ⊆ F (t.val+1) := g.monotone (Nat.le_succ _)
  have hin : part (u ∘ c) S t ⊆ F (t.val+1) :=
    ((part_mono hs).trans (g.active t)).trans diff_subset
  have hs' : F t.val ∪ part (u ∘ c) S t ⊆ F (t.val+1) ∩ (F t.val ∪ S) :=
    subset_inter (union_subset hsub hin) (union_subset_union_right _ part_sub)
  have hh := dim_mono M hs'
  have he := dim_sub M (F (t.val+1)) (F t.val ∪ S)
  rw [← union_assoc,union_eq_self_of_subset_right hsub,g.step] at he
  rw [g.uniform _ _ (part_mono hs) (hf.subset part_sub),image_part] at hh
  omega

lemma Geometry.fill (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite)
    (hq : ∀ t, (part u (c '' S) t).ncard = r t) : dim M S = dim M M.E := by
  have hh (t : Fin m) : dim M (F (t.val+1) ∪ S) ≤ dim M (F t.val ∪ S) + 0 := by
    have := g.cost hs hf t
    rw [hq,min_self] at this
    omega
  have ht := telescope_le (fun k ↦ dim M (F k ∪ S)) hh
  exact le_antisymm (dim_max _ _) (by simpa only [g.bottom,g.end_rank,Finset.sum_const_zero,
    add_zero] using ht)

lemma Geometry.less (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite)
    (hq : ∀ s, (part u (c '' S) s).ncard = quota r t s)
    (h : s ≠ t) : dim M (F (s.val+1) ∪ S) ≤ dim M (F s.val ∪ S) := by
  have hh := g.cost hs hf s
  rw [hq,quota,if_neg h,min_self] at hh
  omega

lemma Geometry.before (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite)
    (hq : ∀ s, (part u (c '' S) s).ncard = quota r t s) (k : ℕ) (hk : k ≤ t.val) :
    dim M (F k ∪ S) ≤ dim M S := by
  induction k with
  | zero => exact (g.bottom _).le
  | succ k ih =>
    have ht : (⟨k,lt_trans (show k < t.val from hk) t.isLt⟩ : Fin m) ≠ t := fun he ↦
      (show k < t.val from hk).ne (congrArg Fin.val he)
    exact (g.less hs hf hq ht).trans (ih (Nat.le_of_lt hk))

lemma Geometry.after (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite)
    (hq : ∀ s, (part u (c '' S) s).ncard = quota r t s)
    (k : ℕ) (hk : k ≤ m) (ht : t.val < k) :
    dim M (F k ∪ S) ≤ dim M (F (t.val+1) ∪ S) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = t.val
    · subst k
      exact le_rfl
    have hh : (⟨k,hk⟩ : Fin m) ≠ t := fun h ↦ he (congrArg Fin.val h)
    exact (g.less hs hf hq hh).trans (ih (Nat.le_of_lt hk) (by omega))

structure Gap {α : Type*} {m : ℕ} (M : Matroid α) (F : ℕ → Set α)
    (S : Set α) (t : Fin m) : Prop where
  rank : dim M S + 1 = dim M M.E
  lower : F t.val ⊆ M.closure S
  upper : ¬ F (t.val+1) ⊆ M.closure S

lemma Geometry.gap (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite)
    (hq : ∀ s, (part u (c '' S) s).ncard = quota r t s)
    (hc : S.ncard + 1 ≤ dim M M.E) : Gap M F S t := by
  have hb := g.before hs hf hq t.val le_rfl
  have ha := g.after hs hf hq m le_rfl t.isLt
  rw [g.end_rank] at ha
  have ht := g.cost hs hf t
  rw [hq,quota,if_pos rfl] at ht
  have := dim_cap M hf
  refine ⟨by omega,closure_of_dim (g.ground t.isLt.le) (by rw [union_comm]; exact hb),?_⟩
  intro hu
  have hh := dim_of_closure hu (hs.trans g.used)
  rw [union_comm] at hh
  omega

lemma Geometry.trace (g : Geometry M F r U c u) (hs : S ⊆ U) (hf : S.Finite)
    (hq : (part u (c '' S) t).ncard = r t - 1) (h : Gap M F S t)
    (hx : x ∈ part (u ∘ c) U t) :
    x ∈ M.closure S ↔ c x ∈ part u (c '' S) t := by
  let X := part (u ∘ c) S t
  have hX : X ⊆ part (u ∘ c) U t := part_mono hs
  have hf' : X.Finite := hf.subset part_sub
  have he : c '' X = part u (c '' S) t := image_part u c S t
  have hc : F t.val ∪ X ⊆ M.closure S :=
    union_subset h.lower (part_sub.trans (M.subset_closure _ (hs.trans g.used)))
  have hh : dim M ((F t.val ∪ X) ∪ {x}) =
      dim M (F t.val) + min (insert (c x) (part u (c '' S) t)).ncard (r t) := by
    rw [union_assoc,union_singleton,g.uniform t _ (insert_subset hx hX) (hf'.insert _),
      image_insert_eq,he]
  constructor
  · intro hmem
    by_contra hn
    have hfull : dim M ((F t.val ∪ X) ∪ {x}) = dim M (F (t.val+1)) := by
      rw [hh,ncard_insert_of_notMem hn ((hf.image c).subset part_sub),hq,g.step]
      have := g.pos t
      omega
    have hsub : (F t.val ∪ X) ∪ {x} ⊆ F (t.val+1) :=
      union_subset (union_subset (g.monotone (Nat.le_succ _)) ((hX.trans (g.active t)).trans
        diff_subset)) (singleton_subset_iff.mpr (g.active t hx).1)
    have hf'' : F (t.val+1) ⊆ M.closure ((F t.val ∪ X) ∪ {x}) :=
      closure_of_dim (g.ground t.isLt) (by rw [union_eq_self_of_subset_left hsub,hfull])
    exact h.upper (hf''.trans (Matroid.closure_subset_closure_of_subset_closure
      (union_subset hc (singleton_subset_iff.mpr hmem))))
  intro hmem
  have hh' : {x} ⊆ M.closure (F t.val ∪ X) := by
    refine closure_of_dim (singleton_subset_iff.mpr (g.used hx.1)) ?_
    rw [hh,insert_eq_of_mem hmem,g.uniform _ _ hX hf',he]
  exact Matroid.closure_subset_closure_of_subset_closure hc (hh' (mem_singleton _))

end Rota.Delta.Layer
