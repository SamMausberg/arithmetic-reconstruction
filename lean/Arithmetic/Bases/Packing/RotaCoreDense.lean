import Arithmetic.Bases.Packing.RotaCoreClone

/-! Completing the ordinary rows through a dense tripartite graph. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular Triangle
variable {α β ι : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {p : α → β} {c b : α → ι} {E : Set ι}
    {U : Set β} {n d t : ℕ}

omit [Fintype β] in
lemma remaining_rows (s : Near p c U E n d t) (b : α → ι) (hι : Fintype.card ι = n)
    (i : ι) (hi : i ∈ Eᶜ) :
    n ≤ {j | ¬ Small.filled (tags U) (splitPoint p (cohort c E)) c b i j}.ncard + 5*t := by
  have hu (x) (hx : splitPoint p (cohort c E) x ∈ tags U) (he : c x = i) :
      x ∈ p ⁻¹' Uᶜ := by
    rw [tagged_iff] at hx
    exact hx.resolve_left (fun hh ↦ hi (he ▸ (show c x ∈ E from hh)))
  have hv := vacancies _ _ _ b i _ hu
  rw [hι] at hv
  exact hv.trans (Nat.add_le_add_left ((s.ordinary i hi).trans (by omega)) _)

omit [Fintype β] in
lemma remaining_columns (h : Input M c n) (s : Near p c U E n d t)
    (hs : Sorted (cohort c E) c b)
    (hu : ∀ j, (part (outer p U (cohort c E)) b j).ncard ≤ 2*t+E.ncard+1) (j : ι) :
    n ≤ {i | ¬ Small.filled (tags U) (splitPoint p (cohort c E)) c b i j}.ncard + 5*t := by
  let F := cohort c E
  let T := outer p U F
  have hf : (part F b j).ncard ≤ E.ncard := by
    refine ncard_le_ncard_of_injOn c (fun _ hx ↦ hx.1) ?_
    exact fun x hx y hy he ↦ hs x hx.1 y hy.1 (hx.2.trans hy.2.symm) he
  have hv : part (F ∪ T) b j ⊆ part F b j ∪ part T b j := by
    rintro x ⟨hx|hx,hb⟩
    · exact .inl ⟨hx,hb⟩
    · exact .inr ⟨hx,hb⟩
  have ht := (ncard_le_ncard hv).trans (ncard_union_le _ _)
  have hk := vacancies (tags U) (splitPoint p F) b c j (F ∪ T)
    (by
      intro x hx _
      by_cases h : x ∈ F
      · exact .inl h
      exact .inr ⟨h,((tagged_iff _ _ _ _).mp hx).resolve_left h⟩)
  have he : {i | ¬ Small.filled (tags U) (splitPoint p F) b c j i} =
      {i | ¬ Small.filled (tags U) (splitPoint p F) c b i j} := by
    ext
    simp only [Small.filled,Set.mem_setOf_eq,and_comm]
  rw [h.card,he] at hk
  have hv' : (part T b j).ncard ≤ 2*t+E.ncard+1 := hu j
  have := s.pos
  have := s.small
  unfold T F at *
  omega

lemma decompose (even : EvenAssertion) (h : Input M c n) (g : Geometry M p n d)
    (s : Near p c U E n d t) (hU : U.ncard ≤ n) (ht : 10^18*t ≤ n)
    (hb : ∀ j, M.IsBase (fiber b j)) (hT : Sorted (outer p U (cohort c E)) c b)
    (hs : Sorted (cohort c E) c b)
    (hu : ∀ j, (part (outer p U (cohort c E)) b j).ncard ≤ 2*t+E.ncard+1) :
    (Small.openGraph (tags U) (splitPoint p (cohort c E)) c b).Decomp := by
  have hc := split_seats g h.rank h.base (cohort c E)
  have hc' := split_seats g h.rank hb (cohort c E)
  have hg := Small.balance hc hc' (split_sorted hT hs) h.card
  have he := Set.ncard_add_ncard_compl E
  rw [Nat.card_eq_fintype_card,h.card] at he
  have := s.pos
  have := s.small
  refine dense_trimmed (O := Eᶜ) even hg (frozen_vacant h hs p U) frozen_point
    (by omega) (by omega) h.card ?_ ?_ (by omega) ht (remaining_rows s b h.card) ?_ ?_
  · rw [ordinary_card]
    exact hU
  · rw [ordinary_card]
    omega
  · intro j
    rw [hg.b]
    exact remaining_columns h s hs hu j
  · intro z
    change n ≤ {i | z.val ∈ splitPoint p (cohort c E) '' fiber c i}.ncard + 5*t
    rw [hc.point]
    exact split_common h g s z

theorem near_packing [Nonempty ι] (even : EvenAssertion)
    (h : Input M c n) (g : Geometry M p n d)
    (s : Near p c U E n d t) (hU : U.ncard ≤ n) (ht : 10^18*t ≤ n) :
    RainbowPacking M c := by
  obtain ⟨b,hb,hT,hs,hu⟩ := ordinary_packing h g s
  have hc := split_seats g h.rank h.base (cohort c E)
  have hc' := split_seats g h.rank hb (cohort c E)
  obtain ⟨w,hw,hq,hp⟩ := Small.complete hc hc' (split_sorted hT hs)
    (decompose even h g s hU ht hb hT hs hu)
  refine ⟨w,?_,fun x y he hcol ↦ hw (w y) he rfl hcol⟩
  intro j
  refine span_contains_base (hb j) ?_ ?_
  · intro x hx
    apply g.parallel
    have hh : splitPoint p (cohort c E) x ∈ splitPoint p (cohort c E) '' fiber w j := by
      rw [hp]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hh
    exact ⟨y,hy,congrArg Prod.fst he⟩
  · have hi : InjOn (splitPoint p (cohort c E)) (fiber b j) :=
      fun x hx y hy he ↦ hc'.uniq x y ((show b x = j from hx).trans
        (show b y = j from hy).symm) he
    rw [← (hq j).encard_image,hp,hi.encard_image,(hb j).encard_eq_eRank]

end Rota.Concentrated
