import Arithmetic.Bases.RepeatedPoints.RotaFullFrameScale
import Arithmetic.Bases.RepeatedPoints.RotaFullFrameBalance

/-! Label sets and their quantitative bounds for one block. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze

structure Board (β ι : Type*) [Fintype β] [Fintype ι] where
  M : Matroid β
  T : ι → Set β
  n : ℕ
  b : ℕ
  v : ℕ
  A : Set ι
  J : Set ι
  F : Set β
  W : Set β
  P : ι → Set β
  ok : Frame M T n b v A J F W P

variable {β ι : Type*} [Fintype β] [Fintype ι]
namespace Board
variable (D : Board β ι)

abbrev r := reserve D.b D.v
abbrev h := budget D.b D.v

lemma scale : Scale D.n D.b D.v :=
  ⟨D.ok.large,D.ok.big,D.ok.width,D.ok.pos⟩

/-- Labels which must use the prescribed placement. -/
def Q (i : ι) : Set β := if i ∈ D.J then D.P i else ∅

/-- Light labels available for auxiliary swaps. -/
def L (i : ι) : Set β := (D.T i ∩ light D.T D.b) \ D.Q i

abbrev t (i : ι) := (D.L i).ncard

variable {D} {i : ι} {x : β}

lemma Q_in (hi : i ∈ D.J) : D.Q i = D.P i := if_pos hi
lemma Q_out (hi : i ∉ D.J) : D.Q i = ∅ := if_neg hi

lemma mem_Q (hx : x ∈ D.Q i) : i ∈ D.J ∧ x ∈ D.P i := by
  by_cases hi : i ∈ D.J
  · exact ⟨hi,(Q_in hi).subset hx⟩
  rw [Q_out hi] at hx
  exact hx.elim

lemma light_swap (hi : i ∈ D.J) (hx : x ∈ D.T i) (hx' : x ∉ D.Q i) :
    x ∈ light D.T D.b :=
  D.ok.buffer i hi ⟨hx,fun hw ↦ hx' ((Q_in hi).symm.subset (D.ok.mark i hi ⟨hx,hw⟩))⟩

lemma shared_private (hx : x ∈ D.Q i) {k : ι} (hk : k ∉ D.J) (hxk : x ∈ D.T k) :
    freq D.T x ≤ D.h := by
  obtain ⟨hi,hp⟩ := mem_Q hx
  exact D.scale.private_le (D.ok.private_count i hi x
    ⟨hp,fun hw ↦ disjoint_left.mp (D.ok.only k hk) hxk hw⟩)

lemma active_eq (hi : i ∈ D.A) : D.L i = D.T i := by
  have hj : i ∉ D.J := disjoint_left.mp D.ok.separate hi
  rw [L,Q_out hj,diff_empty,inter_eq_self_of_subset_left (D.ok.active _ hi)]

lemma buffer_eq (hi : i ∈ D.J) : D.L i = D.T i \ D.Q i := by
  exact Subset.antisymm (fun _ h ↦ ⟨h.1.1,h.2⟩)
    (fun _ h ↦ ⟨⟨h.1,light_swap hi h.1 h.2⟩,h.2⟩)

variable (D)

lemma Q_subset (i : ι) : D.Q i ⊆ D.T i := by
  intro x hx
  exact D.ok.fixed _ (mem_Q hx).1 (mem_Q hx).2

lemma Q_bound (i : ι) : (D.Q i).ncard ≤ D.r := by
  by_cases hi : i ∈ D.J
  · rw [Q_in hi]
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos D.scale.vpos)).mpr
    rw [Nat.mul_comm]
    exact D.ok.small i hi
  simp [Q_out hi]

lemma Q_sum : ∑ i, (D.Q i).ncard ≤ D.b * D.r := by
  calc
    _ ≤ ∑ i, if i ∈ D.J then D.r else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split
      next => exact D.Q_bound i
      next h => simp [Q_out h]
    _ = D.J.ncard * D.r := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,ncard_eq_toFinset_card']
      congr 2
      ext
      simp
    _ = _ := by rw [D.ok.group]

lemma L_subset (i : ι) : D.L i ⊆ D.T i := fun _ hx ↦ hx.1.1

lemma t_le (i : ι) : D.t i ≤ D.b :=
  (ncard_le_ncard (D.L_subset i)).trans_eq (D.ok.sizes i)

lemma buffer_size {i : ι} (hi : i ∈ D.J) : D.b ≤ 2 * D.t i := by
  have he := ncard_diff_add_ncard_of_subset (D.Q_subset i)
  rw [← buffer_eq hi,D.ok.sizes i] at he
  have hh := D.Q_bound i
  have hs := D.scale.buffer_width
  change 4 * D.r ≤ D.b at hs
  unfold t
  omega

lemma t_min (i : ι) : D.b ≤ D.v * D.t i := by
  by_cases hi : i ∈ D.J
  · exact (D.buffer_size hi).trans
      (Nat.mul_le_mul_right _ (show 2 ≤ D.v from le_trans (by decide) D.ok.large))
  by_cases ha : i ∈ D.A
  · rw [t,active_eq ha,D.ok.sizes]
    exact Nat.le_mul_of_pos_left _ D.scale.vpos
  rw [t,L,Q_out hi,diff_empty]
  exact D.ok.passive i ha hi

end Board
end Rota.Full.Freeze
