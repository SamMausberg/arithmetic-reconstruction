import Arithmetic.Bases.Layers.DeltaLayerHall

/-! Intrinsic class labels in a matroid contraction. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

def point {α : Type*} (M : Matroid α) (X : Set α) (x : α) := M.closure (insert x X)

/-- The simplification of the specified restriction of the contraction
by X has the uniform rank formula. -/
def UniformOver {α : Type*} (M : Matroid α) (X V : Set α) (d : ℕ) : Prop :=
  ∀ S ⊆ V, S.Finite → dim M (X ∪ S) = dim M X + min (point M X '' S).ncard d

variable {α β ι : Type*} {m : ℕ} {M : Matroid α} [M.RankFinite] {F : ℕ → Set α}
    {r : Fin m → ℕ} {U S T X Y : Set α} {c : α → β} {u : β → Fin m} {B : ι → Set α}
    {t s : Fin m} {x : α}
variable {V : Set α} {d : ℕ} {y : α}

lemma dim_empty (M : Matroid α) : dim M ∅ = 0 := by simp [dim]

lemma point_iff (hX : X ⊆ M.E) (hx : x ∈ M.E \ M.closure X)
    (hy : y ∈ M.E \ M.closure X) :
    point M X x = point M X y ↔ y ∈ M.closure (insert x X) := by
  have hy' : y ∈ point M X y := M.subset_closure _ (insert_subset hy.1 hX) (mem_insert _ _)
  constructor
  · exact fun he ↦ he.symm.subset hy'
  intro h
  have he : dim M (insert y X) = dim M (insert x X) :=
    (dim_insert hy).trans (dim_insert hx).symm
  have hu : insert y X ⊆ M.closure (insert x X) :=
    insert_subset h (M.subset_closure_of_subset (subset_insert _ _) (insert_subset hx.1 hX))
  have hs : M.closure (insert y X) ⊆ M.closure (insert x X) :=
    Matroid.closure_subset_closure_of_subset_closure hu
  have ht : dim M (M.closure (insert x X)) ≤ dim M (M.closure (insert y X)) := by
    rw [dim_closure,dim_closure,he]
  have hh := (M.isRkFinite_set _).closure_eq_closure_of_subset_of_eRk_ge_eRk hs
    (by rw [← dim_cast,← dim_cast]; exact ENat.coe_le_coe.mpr ht)
  rw [M.closure_closure,M.closure_closure] at hh
  exact hh.symm

omit [M.RankFinite] in
lemma point_inj (h : M.Indep S) : InjOn (point M ∅) S := by
  intro x hx y hy he
  by_contra hn
  have hh : x ∈ point M ∅ x := M.subset_closure _
    (insert_subset (h.subset_ground hx) (empty_subset _)) (mem_insert _ _)
  rw [he] at hh
  exact h.notMem_closure_diff_of_mem hx (M.closure_mono
    (show insert y (∅ : Set α) ⊆ S \ {x} from insert_subset ⟨hy,Ne.symm hn⟩ (empty_subset _)) hh)

lemma UniformOver.indep (h : M.Indep S) (hs : S.ncard ≤ d) : UniformOver M ∅ S d := by
  intro T ht hf
  rw [empty_union,dim_empty,zero_add,dim_indep (h.subset ht),
    ncard_image_of_injOn (point_inj (h.subset ht)),min_eq_left ((ncard_le_ncard ht h.finite).trans hs)]

lemma UniformOver.small (hX : X ⊆ Y) (hY : Y ⊆ M.E)
    (hV : V ⊆ Y \ M.closure X) (hr : dim M Y = dim M X + d) (hd : d ≤ 2) :
    UniformOver M X V d := by
  intro S hs hf
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  have hE := hX.trans hY
  have hl (z : α) (hz : z ∈ S) : z ∈ M.E \ M.closure X :=
    ⟨hY (hV (hs hz)).1,(hV (hs hz)).2⟩
  have h₁ := dim_mono M (insert_subset (.inr hx) (show X ⊆ X ∪ S from subset_union_left))
  rw [dim_insert (hl x hx)] at h₁
  have h₂ := dim_mono M (show X ∪ S ⊆ Y from union_subset hX
    ((hs.trans hV).trans diff_subset))
  have ha : (point M X '' S).Finite := hf.image _
  by_cases hb : (point M X '' S).ncard ≤ 1
  · have ho : S ⊆ M.closure (insert x X) := fun z hz ↦
      (point_iff hE (hl x hx) (hl z hz)).mp ((ncard_le_one_iff ha).mp hb
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hz))
    have hm := dim_mono M (show X ∪ S ⊆ M.closure (insert x X) from union_subset
      (M.subset_closure_of_subset (subset_insert _ _) (insert_subset (hl _ hx).1 hE)) ho)
    rw [dim_closure,dim_insert (hl _ hx)] at hm
    have hh := (ncard_pos ha).mpr (show (point M X '' S).Nonempty from
      ⟨_,mem_image_of_mem _ hx⟩)
    omega
  obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,hne⟩ := (one_lt_ncard ha).mp (Nat.lt_of_not_ge hb)
  have hn : z ∈ M.E \ M.closure (insert y X) :=
    ⟨(hl z hz).1,fun h ↦ hne ((point_iff hE (hl _ hy) (hl _ hz)).mpr h)⟩
  have hm := dim_mono M (show insert z (insert y X) ⊆ X ∪ S from
    insert_subset (.inr hz) (insert_subset (.inr hy) subset_union_left))
  rw [dim_insert hn,dim_insert (hl _ hy)] at hm
  omega

omit [M.RankFinite] in
lemma point_closure (hX : X ⊆ M.E) (hx : x ∈ M.E) :
    point M (M.closure X) x = point M X x := by
  have hs : insert x X ⊆ insert x (M.closure X) := insert_subset_insert (M.subset_closure _ hX)
  have ht : insert x (M.closure X) ⊆ M.closure (insert x X) :=
    insert_subset (M.subset_closure _ (insert_subset hx hX) (mem_insert _ _))
      (M.closure_mono (subset_insert _ _))
  exact Subset.antisymm (Matroid.closure_subset_closure_of_subset_closure ht) (M.closure_mono hs)

omit [M.RankFinite] in
lemma UniformOver.closure (hX : X ⊆ M.E) (hV : V ⊆ M.E) (h : UniformOver M X V d) :
    UniformOver M (M.closure X) V d := by
  intro S hs hf
  have he : point M (M.closure X) '' S = point M X '' S :=
    image_congr (fun _ hx ↦ point_closure hX (hV (hs hx)))
  have hh : dim M (M.closure X ∪ S) = dim M (X ∪ S) :=
    congrArg ENat.toNat (M.eRk_union_closure_left_eq X S)
  rw [hh,dim_closure,he,h S hs hf]

end Rota.Delta.Layer
