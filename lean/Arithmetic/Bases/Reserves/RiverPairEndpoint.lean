import Arithmetic.Bases.Reserves.RiverPairGreedy
/-!
# Completion in the auxiliary row and the deficit at either endpoint
-/
noncomputable section
namespace Rota.Girth.River.Pair
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}


def bit (U : Set α) (x : α) := if x ∈ U then 1 else 0

omit [Fintype ι] in
lemma count_insert (U : Set α) (hx : x ∉ Q) :
    (insert x Q ∩ U).ncard = (Q ∩ U).ncard + bit U x := by
  by_cases h : x ∈ U
  · rw [insert_inter_of_mem h,ncard_insert_of_notMem (show x ∉ Q ∩ U from fun h ↦ hx h.1)]
    simp [bit,h]
  rw [insert_inter_of_notMem h]
  simp [bit,h]

lemma Data.residual_min (h : Data M c n) (hu : c u = i) (hv : c v = i)
    (hne : u ≠ v) (U : Set α) :
    rk M U ≤ residual M u v U + gap M c U i + bit U u + bit U v := by
  have hi : {u,v} ⊆ fiber c i := by rintro x (rfl|rfl) <;> assumption
  have hb : M.Indep ({u,v} ∪ (fiber c i ∩ U)) :=
    (h.base i).indep.subset (union_subset hi inter_subset_left)
  have hl := rk_mono M (union_subset_union_right ({u,v} : Set α)
    (show fiber c i ∩ U ⊆ U from inter_subset_right))
  rw [rk_of_indep hb] at hl
  have he := ncard_union_add_ncard_inter ({u,v} : Set α) (fiber c i ∩ U)
  rw [← inter_assoc,inter_eq_self_of_subset_left hi, count_insert U
    (show u ∉ ({v} : Set α) from hne), ncard_pair hne] at he
  have hh := count_insert U (show v ∉ (∅ : Set α) by simp)
  simp only [insert_empty_eq, empty_inter, ncard_empty, Nat.zero_add] at hh
  rw [hh] at he
  have := h.gap_eq U i
  unfold residual
  omega

lemma Data.recover (h : Data M c n) (hout : v ∉ M.closure S)
    (high : ∀ y : α, c y = j → y ∉ M.closure S → w y ≤ w x)
    (t : ℝ) :
    bit (level w t) v ≤ gap M c (level w t) j + bit (level w t) x := by
  by_cases hv : v ∈ level w t
  · by_cases hx : x ∈ level w t
    · simp [bit,hv,hx]
    let U := level w t
    have he : fiber c j ∩ U ⊆ M.closure S ∩ U := by
      intro y hy
      refine ⟨?_,hy.2⟩
      by_contra h0
      exact hx (le_trans (show t ≤ w y from hy.2) (high y hy.1 h0))
    have hl := rk_mono M he
    rw [rk_of_indep ((h.base j).indep.subset inter_subset_left)] at hl
    have hh := Power.submodular M (M.closure S) U
    have hg := rk_mono M (show insert v S ⊆ M.closure S ∪ U from
      insert_subset (Or.inr hv) ((M.subset_closure S (fun y _ ↦ h.every y)).trans subset_union_left))
    rw [rank_out (h.every v) hout] at hg
    rw [rk_closure] at hh
    have := h.gap_eq U j
    simp only [bit, if_pos hv,if_neg hx]
    change 1 ≤ gap M c U j + 0
    omega
  simp [bit,hv]

omit [Fintype α] [Fintype ι] in
lemma residual_swap (M : Matroid α) (u v : α) :
    residual M u v = residual M v u := by
  funext U
  unfold residual
  rw [pair_comm u v]

lemma Data.endpoint (h : Data M c n) (hm : m + 2 = n) (hij : i ≠ j)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v)
    (hind : M.Indep ({u,v} ∪ Q)) (hcard : Q.ncard = m) (hc : InjOn c Q)
    (hmiss : ∀ x ∈ Q, c x ≠ i ∧ c x ≠ j) (w : α → ℝ) :
    ∃ p : α, c p = j ∧ Rainbow M c (insert p (insert u Q)) ∧
      ∀ t, let U := level w t
           loss M (insert p (insert u Q)) U + (Q ∩ U).ncard ≤
             residual M u v U + gap M c U i + gap M c U j := by
  have ha : u ∉ Q := fun hx ↦ (hmiss u hx).1 hu
  have hb : v ∉ Q := fun hx ↦ (hmiss v hx).1 hv
  have hno : v ∉ insert u Q := by simp [hb,hne.symm]
  rw [pair_comm u v,insert_union,singleton_union] at hind
  have hi := hind.subset (subset_insert v _)
  have hout := ((hi.insert_indep_iff_of_notMem hno).mp hind).2
  have hr : rk M (insert u Q) = m + 1 := by
    rw [rk_of_indep hi,ncard_insert_of_notMem ha,hcard]
  obtain ⟨p,hp,houtp,high⟩ := h.select w j (S := insert u Q) (by omega)
  have hnp : p ∉ insert u Q := fun hx ↦ houtp (M.mem_closure_of_mem hx hi.subset_ground)
  have hip := (hi.insert_indep_iff_of_notMem hnp).mpr ⟨h.every p,houtp⟩
  refine ⟨p,hp,⟨?_,?_⟩,?_⟩
  · apply hip.isBase_of_eRk_ge (toFinite _)
    rw [M.eRank_def,h.ground,← eRk_cast, ← eRk_cast,h.rank,
      rank_out (h.every _) houtp,hr,hm]
  · apply inject_add (inject_add hc (fun y hy he ↦ (hmiss y hy).1 (he.trans hu)))
    rintro y (rfl|hy) he
    · exact hij (hu.symm.trans (he.trans hp))
    exact (hmiss y hy).2 (he.trans hp)
  intro t
  let U := level w t
  have hguard := h.residual_min hu hv hne U
  have hrec : bit U v ≤ gap M c U j + bit U p := h.recover hout high t
  have hle := rk_mono M (show insert p (insert u Q) ∩ U ⊆ U from inter_subset_right)
  rw [rk_of_indep (hip.subset inter_subset_left),count_insert U hnp,count_insert U ha] at hle
  change loss M (insert p (insert u Q)) U + _ ≤ _
  unfold loss
  rw [count_insert U hnp,count_insert U ha]
  change _ + (Q ∩ U).ncard ≤ residual M u v U + gap M c U i + gap M c U j
  omega

end Rota.Girth.River.Pair
