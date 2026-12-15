import Arithmetic.Bases.Prefix.DeltaResidual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting the total rank seen in a family of windows. An additional
    allowance is needed only for a parallel class on all but at most one
    coordinate. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Delta

variable {α ι : Type*} {n : ℕ} {B C : Set α} {a b : α}

def event (p : Prop) : ℕ := if p then 1 else 0

lemma event_sum [Fintype ι] (P : ι → Prop) :
    (∑ i, event (P i)) = {i | P i}.ncard := by
  rw [ncard_eq_toFinset_card',toFinset_setOf]
  simp only [event,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

/-- A nonempty set of d coordinates meets at least min(n,d+2) windows. -/
def Spread (W : ι → Set α) (B : Set α) (n : ℕ) : Prop :=
  ∀ C ⊆ B, C.Nonempty → min n (C.ncard+2) ≤ {i | (W i ∩ C).Nonempty}.ncard

namespace Rank
variable (L : Rank α)

/-- The nonloops parallel to a, including a. -/
def parallelSet (a : α) := L.live ∩ L.cl {a}

lemma mem_parallel (ha : a ∈ L.live) : a ∈ L.parallelSet a :=
  ⟨ha,L.subset_cl _ (mem_singleton _)⟩

lemma parallel_sub (a : α) : L.parallelSet a ⊆ L.live := inter_subset_left

lemma over_point_live (a : α) : (L.over {a}).live = L.live \ L.parallelSet a := by
  ext b
  have hh := L.over_le {a} {b}
  have hc := L.singleton b
  simp only [mem_diff,parallelSet,mem_inter_iff,mem_live,L.mem_cl_iff]
  omega

variable [Finite α]

lemma live_count : L univ ≤ L.live.ncard :=
  L.live_rank ▸ L.cap L.live

lemma parallel_rank (ha : a ∈ L.live) : L (L.parallelSet a) = 1 := by
  have hh := L.mono (show L.parallelSet a ⊆ L.cl {a} from inter_subset_right)
  rw [L.cl_rank,show L {a} = 1 from ha] at hh
  exact hh.antisymm (L.rank_pos_of_live (L.mem_parallel ha) ha)

lemma parallel_count (a : α) :
    (L.over {a}).live.ncard + (L.parallelSet a).ncard = L.live.ncard := by
  rw [L.over_point_live]
  exact ncard_diff_add_ncard_of_subset (L.parallel_sub a)

lemma load_point (ha : a ∈ L.live) (S : Set α) :
    L.over {a} S + event (S ∩ L.parallelSet a).Nonempty ≤ L S := by
  by_cases hh : (S ∩ L.parallelSet a).Nonempty
  · rw [event,if_pos hh]
    obtain ⟨b,hb,hb'⟩ := hh
    have he := L.cl_congr ha hb'.1 (fun h ↦ (L.ind_pair_iff.mp h).2 hb'.2)
    have hm : {a} ⊆ L.cl S :=
      singleton_subset_iff.mpr (by
        have hs := L.subset_cl {a} (mem_singleton _)
        rw [he] at hs
        exact L.cl_mono (singleton_subset_iff.mpr hb) hs)
    have hs := (L.cl_sub_iff _ _).mp hm
    rw [union_comm] at hs
    have ht := L.over_add {a} S
    rw [show L {a} = 1 from ha,hs] at ht
    exact ht.le
  rw [event,if_neg hh,add_zero]
  exact L.over_le _ _

variable [Fintype ι] {W : ι → Set α}

lemma load_layer (hw : Spread W B n) (hl : L.live ⊆ B) (ha : a ∈ L.live) :
    (∑ i, L.over {a} (W i)) + min n ((L.parallelSet a).ncard+2) ≤ ∑ i, L (W i) := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ L.load_point ha (W i))
  rw [Finset.sum_add_distrib,event_sum] at hh
  exact (Nat.add_le_add_left
    (hw _ ((L.parallel_sub _).trans hl) ⟨a,L.mem_parallel ha⟩) _).trans hh

lemma load_basic {L : Rank α} (hw : Spread W B n) (hl : L.live ⊆ B)
    (hc : L.live.ncard + 3 ≤ n + L univ) :
    L.live.ncard + 2 * L univ ≤ ∑ i, L (W i) := by
  by_cases he : L univ = 0
  · have hn : L.live = ∅ := eq_empty_of_forall_notMem (fun x hx ↦ by
      have hh := L.max {x}
      rw [show L {x} = 1 from hx,he] at hh
      omega)
    rw [hn,ncard_empty,he]
    exact Nat.zero_le _
  obtain ⟨a,_,ha⟩ := L.rank_pos_iff.mp (Nat.pos_of_ne_zero he)
  have ha' : a ∈ L.live := ha
  have hm := L.parallel_count a
  have hr := L.over_univ {a}
  rw [ha] at hr
  have hp : 0 < (L.parallelSet a).ncard := (ncard_pos).mpr ⟨a,L.mem_parallel ha'⟩
  have hk := (L.over {a}).live_count
  have hsub : (L.over {a}).live ⊆ B := by
    rw [L.over_point_live]
    exact diff_subset.trans hl
  have h := load_basic hw hsub (by omega)
  have hs := L.load_layer hw hl ha'
  omega
termination_by L univ
decreasing_by omega

/-- A global estimate. The parameter f covers the loss from a rank-one
    layer with at least n−1 coordinates. -/
theorem load (hw : Spread W B n) (hl : L.live ⊆ B)
    (hB : B.ncard = n) (hn : 5 ≤ n) (hi : Fintype.card ι = n)
    (hW : ∀ i, W i ⊆ B) (ht : ∀ i, (W i).ncard = 3) (f : ℕ)
    (hf : ∀ C ⊆ L.live, L C = 1 → n ≤ C.ncard+1 → C.ncard+2 ≤ n+f) :
    L.live.ncard + 2 * L univ ≤ (∑ i, L (W i)) + f := by
  have hm := ncard_le_ncard hl
  by_cases hs : L.live.ncard + 3 ≤ n + L univ
  · exact (load_basic hw hl hs).trans (Nat.le_add_right _ _)
  have hr : 0 < L univ := by
    by_contra! he
    have hz : 0 < L.live.ncard := by omega
    obtain ⟨x,hx⟩ := (ncard_pos).mp hz
    have hh := L.max {x}
    rw [show L {x} = 1 from hx] at hh
    omega
  by_cases hex : ∃ a ∈ L.live, (L.over {a}).live.ncard + 3 ≤ n + L.over {a} univ
  · obtain ⟨a,ha,hc⟩ := hex
    have hsub : (L.over {a}).live ⊆ B := by
      rw [L.over_point_live]
      exact diff_subset.trans hl
    have hk := load_basic hw hsub hc
    have hu := L.load_layer hw hl ha
    have hv := L.parallel_count a
    have hq := L.over_univ {a}
    rw [show L {a} = 1 from ha] at hq
    have hh : (L.parallelSet a).ncard + 2 ≤ n + f := by
      by_cases hle : n ≤ (L.parallelSet a).ncard+1
      · exact hf _ (L.parallel_sub a) (L.parallel_rank ha) hle
      omega
    omega
  push_neg at hex
  obtain ⟨a,_,ha⟩ := L.rank_pos_iff.mp hr
  have ha' : a ∈ L.live := ha
  have hq := L.over_univ {a}
  rw [ha] at hq
  have hu := hex _ ha'
  have hv := L.parallel_count a
  have hp : 0 < (L.parallelSet a).ncard := (ncard_pos).mpr ⟨a,L.mem_parallel ha'⟩
  have hr' : L univ = 2 := by
    by_contra h
    have hz : L.over {a} univ = 0 := by omega
    have hl' : (L.over {a}).live = ∅ := eq_empty_of_forall_notMem (fun x hx ↦ by
      have hh := (L.over {a}).max {x}
      rw [show L.over {a} {x} = 1 from hx,hz] at hh
      omega)
    rw [hl',ncard_empty] at hu
    omega
  have he : L.live = B := eq_of_subset_of_ncard_le hl (by omega)
  have hw' (i : ι) : 2 ≤ L (W i) := by
    obtain ⟨x,hx,y,hy,hxy⟩ := (one_lt_ncard).mp (by rw [ht]; omega : 1 < (W i).ncard)
    have hx' : x ∈ L.live := he ▸ hW i hx
    have hy' : y ∈ L.live := he ▸ hW i hy
    refine L.rank_two_iff.mpr ⟨x,hx,y,hy,?_⟩
    apply L.ind_pair_iff.mpr
    refine ⟨hx',?_⟩
    intro h
    have hs : 1 < (L.parallelSet x).ncard :=
      (one_lt_ncard).mpr ⟨x,L.mem_parallel hx',y,⟨hy',h⟩,hxy⟩
    have hh := L.parallel_count x
    have h₁ := L.over_univ {x}
    rw [show L {x} = 1 from hx'] at h₁
    have h₂ := hex _ hx'
    omega
  have hbound := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hw' i)
  rw [Finset.sum_const,Finset.card_univ,hi,smul_eq_mul] at hbound
  omega

end Rank
end Rota.Delta
