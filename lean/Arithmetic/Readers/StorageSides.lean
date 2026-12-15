import Arithmetic.Readers.StorageDoubleCover
import Arithmetic.Readers.StorageLayout

/-!
Ranks on ordered edges. The outgoing capacity at i is measured by
the joint observation of the requested pair intersections with i.
Reversing the arcs gives the incoming capacities.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq I]

def sideKernel (A : I → Submodule K V) (i : I) (e : I × I) :=
  if i = e.1 then pairKernel A e else ⊤

def sideCut (A : I → Submodule K V) (i : I) (s : Finset (I × I)) :=
  cutKer ⊤ (sideKernel A i) s

variable (A : I → Submodule K V)

lemma pairKernel_swap (e : I × I) : pairKernel A e.swap = pairKernel A e := by
  simp only [pairKernel,Prod.fst_swap,Prod.snd_swap,eq_comm (a:=e.2),sup_comm (A e.2)]

lemma sideCut_empty (i : I) : sideCut A i ∅ = ⊤ := cut_empty _ _

lemma sideCut_mono (i : I) {s t : Finset (I × I)} (h : s ⊆ t) :
    sideCut A i t ≤ sideCut A i s := cut_mono _ _ h

lemma sideCut_inc (i : I) (s : Finset (I × I)) : A i ≤ sideCut A i s := by
  apply le_cutKer.mpr
  refine ⟨le_top,?_⟩
  intro e _
  unfold sideKernel
  split
  next h => exact incident_le A (Or.inl h)
  · exact le_top

lemma sideCut_pair {i j : I} {s : Finset (I × I)} (he : (i,j) ∈ s) (ne : i ≠ j) :
    sideCut A i s ≤ A i ⊔ A j := by
  have p := cut_one ⊤ (sideKernel A i) he
  simpa only [sideKernel,pairKernel,if_pos rfl,if_neg ne] using p

lemma pairKernel_block (N : ℕ) (e : I × I) :
    pairKernel (fun i => block N (A i)) e = block N (pairKernel A e) := by
  unfold pairKernel
  split
  · exact (block_top N).symm
  · exact block_sup N _ _

lemma cut_block {E : Type*} (N : ℕ) (P : E → Submodule K V) (s : Finset E) :
    cutKer ⊤ (fun e => block N (P e)) s = block N (cutKer ⊤ P s) := by
  induction s using Finset.induction_on with
  | empty => rw [cut_empty,cut_empty,block_top]
  | @insert e s _ ih =>
    rw [cut_insert,cut_insert,ih,block_inf]

lemma sideCut_block (N : ℕ) (i : I) (s : Finset (I × I)) :
    sideCut (fun j => block N (A j)) i s = block N (sideCut A i s) := by
  have p : sideKernel (fun j => block N (A j)) i =
      fun e => block N (sideKernel A i e) := by
    ext1 e
    unfold sideKernel
    split
    · exact pairKernel_block A N e
    · exact (block_top N).symm
  unfold sideCut
  rw [p,cut_block]

variable [FiniteDimensional K V]

lemma pair_rank_block (N : ℕ) (s : Finset (I × I)) :
    kRank ⊤ (pairKernel (fun i => block N (A i))) s = N * kRank ⊤ (pairKernel A) s := by
  have p := funext (pairKernel_block A N)
  rw [p,rank_cut,rank_cut,cut_block,finrank_block,finrank_top,finrank_top,finrank_pi_fintype,
    Nat.mul_sub]
  simp

variable [Fintype I]

def outRank := PolyRank.joint (fun i => kRank ⊤ (sideKernel A i))

lemma outRank_val (s : Finset (I × I)) :
    outRank A s = ∑ i, kRank ⊤ (sideKernel A i) s := rfl

lemma outRank_cost (s : Finset (I × I)) :
    ((outRank A s : ℕ) : ℝ) = ∑ i, (dimV K V - rd (sideCut A i s)) := by
  rw [outRank_val,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rd_cut,rd_top,sideCut]

lemma outRank_one (i : I) (s t : Finset (I × I)) (head : ∀ e ∈ t, i = e.1)
    (rel : ∀ e ∈ t, ∃ v ∈ s, pairKernel A v ≤ pairKernel A e) :
    outRank A t ≤ kRank ⊤ (pairKernel A) s := by
  rw [outRank_val,Fintype.sum_eq_single i]
  · have inc : cutKer ⊤ (pairKernel A) s ≤ sideCut A i t := by
      refine le_cutKer.mpr ⟨le_top,?_⟩
      intro e he
      obtain ⟨v,hv,pv⟩ := rel e he
      rw [sideKernel,if_pos (head e he)]
      exact (cut_one _ _ hv).trans pv
    rw [rank_cut,rank_cut]
    exact Nat.sub_le_sub_left (Submodule.finrank_mono inc) _
  · intro j ne
    have z : cutKer ⊤ (sideKernel A j) t = ⊤ := by
      apply top_unique
      refine le_cutKer.mpr ⟨le_top,?_⟩
      intro e he
      rw [sideKernel,if_neg (fun c => ne (c.trans (head e he).symm))]
    rw [rank_cut,z,Nat.sub_self]

lemma row_capacity {x : I × I → ℕ}
    (f : (outRank A).Feasible Finset.univ x) (g : (outRank A).reverse.Feasible Finset.univ x)
    (i : I) (s : Finset (I × I)) :
    (∑ e ∈ s, rowCount x i e) ≤ 2 * kRank ⊤ (pairKernel A) s := by
  let u := s.filter (fun e => i = e.1)
  let v := s.filter (fun e => i = e.2)
  have a := f u (Finset.subset_univ _)
  have b := g v (Finset.subset_univ _)
  have a' := outRank_one A i s u (fun _ he => (Finset.mem_filter.mp he).2)
    (fun e he => ⟨e,(Finset.mem_filter.mp he).1,le_rfl⟩)
  have b' : (outRank A).reverse v ≤ kRank ⊤ (pairKernel A) s := by
    rw [PolyRank.reverse_val]
    apply outRank_one A i
    · exact fun _ he => (Finset.mem_filter.mp (mem_flip.mp he)).2
    · exact fun e he => ⟨e.swap,(Finset.mem_filter.mp (mem_flip.mp he)).1,
        (pairKernel_swap A e).le⟩
  have p : (∑ e ∈ s, rowCount x i e) ≤ (∑ e ∈ u, x e) + ∑ e ∈ v, x e := by
    unfold u v
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : i=e.1 <;> by_cases k : i=e.2 <;> simp [rowCount,incident,h,k]
  rw [two_mul]
  exact p.trans (Nat.add_le_add (a.trans a') (b.trans b'))

end ExactStorage
end
