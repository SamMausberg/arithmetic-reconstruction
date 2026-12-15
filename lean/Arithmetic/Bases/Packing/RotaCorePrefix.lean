import Arithmetic.Bases.Packing.RotaCoreWidth
import Arithmetic.Bases.Packing.RotaCorePartial

/-! Assembly of the capacitated prefix. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c a b w : α → ι} {E I A : Set ι}
    {D R F X : Set α} {U : Set β} {n d t : ℕ}

lemma finish_prefix (h : Input M c n) (g : Geometry M p n d) (s : Near p c U E n d t)
    (r : Groups E I A n t) (i : Initial p c U E A D a)
    (re : Reserve M c F R) (hf : n-rk M F < E.ncard+d)
    (z : Routed M p c (E ∪ I) F R b) :
    ∃ w, Piece p c E (cohort c E) w ∧ EqOn w a (D \ R) ∧ EqOn w b (R ∩ cohort c E) := by
  have hd : Disjoint (D \ R) (R ∩ cohort c E) :=
    disjoint_left.mpr (fun _ hx hy ↦ hx.2 hy.1)
  have sep : ∀ x ∈ D \ R, ∀ y ∈ R ∩ cohort c E, a x = b y → c x ≠ c y ∧ p x ≠ p y := by
    intro x hx y hy he
    have hy' : y ∈ R ∩ cohort c (E ∪ I) := ⟨hy.1,.inl hy.2⟩
    exact (disjoint_left.mp r.apart (i.slots x hx.1) (he.symm ▸ z.inside y hy')).elim
  obtain ⟨u,hu,h₁,h₂⟩ := (i.piece.matches diff_subset).merge
    (z.restrict subset_union_left) hd sep
  have hs (k : ι) (_ : k ∈ E) :
      (part ((D \ R) ∪ (R ∩ cohort c E)) c k).ncard + 2*E.ncard ≤ n := by
    have ht : part ((D \ R) ∪ (R ∩ cohort c E)) c k ⊆ part D c k ∪ part R c k := by
      rintro x ⟨hx|hx,hc⟩
      · exact .inl ⟨hx.1,hc⟩
      · exact .inr ⟨hx.1,hc⟩
    have hl := (ncard_le_ncard ht).trans (ncard_union_le _ _)
    rw [re.size h] at hl
    have := i.row k
    have := s.small
    have := s.tiny
    have := r.wa
    omega
  obtain ⟨w,hw,he⟩ := hu.finish h (h.clean g) hs
  exact ⟨w,hw,fun _ hx ↦ (he (.inl hx)).trans (h₁ hx),fun _ hx ↦ (he (.inr hx)).trans (h₂ hx)⟩

lemma protected_value (h : Input M c n) (r : Groups E I A n t) (s : Near p c U E n d t)
    (m : MinimalAt M c E I A D a F n d) (z : Routed M p c (E ∪ I) F R b)
    (hx : n-rk M X < E.ncard+d) :
    (I.ncard + E.ncard) * (n-rk M X) ≤
      (cohort c I \ X).ncard + (value M D a A X + value M (R ∩ cohort c E) b (E ∪ I) X) := by
  let Z := F ∪ X
  let v := value M (R ∩ cohort c E) b (E ∪ I)
  have hp : (I.ncard + E.ncard)*n ≤ potential M c E I A D a X + v X := by
    by_cases he : potential M c E I A D a X < (I.ncard + E.ncard)*n
    · have h₁ : (I.ncard+E.ncard)*(n-rk M Z) ≤ v Z + (cohort c I \ Z).ncard :=
        z.protect h r.separate subset_union_left
      have h₂ : v Z ≤ v X := value_decreasing _ _ _ _ subset_union_right
      have h₃ : potential M c E I A D a Z ≤ potential M c E I A D a X := m X hx he
      rw [potential_expand _ _ _ _ _ _ _ _ (r.count s).1] at h₃
      rw [Nat.mul_sub] at h₁
      omega
    · omega
  rw [potential_expand _ _ _ _ _ _ _ _ (r.count s).1] at hp
  rw [Nat.mul_sub]
  unfold v at hp
  omega

theorem make_prefix [Fintype β] (h : Input M c n) (g : Geometry M p n d)
    (s : Near p c U E n d t) (r : Groups E I A n t) :
    ∃ w, Prefix M c w E I n := by
  obtain ⟨D,a,i⟩ := s.initial (h.clean g) r
  obtain ⟨F,R,hf,re,m⟩ := choose_core h g r s i
  have hw : 4*(n-rk M F) ≤ (E ∪ I).ncard + 3 := by
    rw [Set.ncard_union_eq r.separate]
    have := s.small
    have := s.tiny
    have := r.wi
    omega
  obtain ⟨b,z⟩ := re.route h g hw
  obtain ⟨w,pw,h₁,h₂⟩ := finish_prefix h g s r i re hf z
  have hj (j : ι) : (part (cohort c E) w j).ncard = E.ncard := by
    apply pw.full_col
    intro k hk
    have he : part (cohort c E) c k = fiber c k := by
      ext x
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨show c x ∈ E from (show c x = k from h).symm ▸ hk,h⟩⟩
    have hv : used (cohort c E) c w k = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (subset_univ _) ?_
      rw [pw.used_card,he,h.rows,Set.ncard_univ,Nat.card_eq_fintype_card,h.card]
    simp [hv]
  refine ⟨w,pw.sorted,hj,?_,capacity_of_value h r.separate ?_⟩
  · intro j
    apply g.free (pw.point j)
    rw [hj]
    have := s.small
    have := s.tiny
    omega
  intro X
  by_cases hx : E.ncard+d ≤ n-rk M X
  · exact high_corank h g pw s.pos hx I
  refine le_trans (protected_value h r s m z (lt_of_not_ge hx)) (Nat.add_le_add_left ?_ _)
  refine le_trans (Nat.add_le_add
    (value_mono _ _ _ (diff_subset.trans i.piece.inside) h₁)
    (value_mono _ _ _ inter_subset_right h₂)) ?_
  exact value_merge _ _ _ _ r.apart

theorem ordinary_packing [Fintype β] [Nonempty ι] (h : Input M c n) (g : Geometry M p n d)
    (s : Near p c U E n d t) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧ Sorted (outer p U (cohort c E)) c b ∧
      Sorted (cohort c E) c b ∧ ∀ j, (part (outer p U (cohort c E)) b j).ncard ≤ 2*t+E.ncard+1 := by
  obtain ⟨I,A,r⟩ := s.groups h.card
  obtain ⟨w,pw⟩ := make_prefix h g s r
  have := s.pos
  have := s.small
  have := s.tiny
  refine frozen_packing h pw (g.copies U _) ?_ ?_ (by omega) ?_
  · intro i
    by_cases hi : i ∈ E
    · have he : part (outer p U (cohort c E)) c i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun x hx ↦ hx.1.1 (show c x ∈ E from hx.2.symm ▸ hi)
      simp [he]
    refine le_trans (Set.ncard_le_ncard ?_) (s.ordinary i hi)
    exact fun _ hx ↦ ⟨hx.1.2,hx.2⟩
  · exact disjoint_left.mpr (fun _ hx hy ↦ hy.1 hx)
  · have := h.countGroups r.separate
    have := r.wi
    omega

end Rota.Concentrated
