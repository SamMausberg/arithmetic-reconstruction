import Arithmetic.Bases.RepeatedPoints.RotaFullBufferDraw
import Arithmetic.Bases.RepeatedPoints.RotaFullPickSteady

/-! Add the fixed and the sampled buffer labels to the active allocation. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
    (X : Config M B n d L h k m) (Y : Template X)
    {Z : Action β ι L h} {g : ι × β → Bool} {Q : ι → Set β}

def fill (Q : ι → Set β) (i : ι) : Set β := X.fixed i ∪ Q i

def augment (Z : Action β ι L h) (Q : ι → Set β) : Action β ι L h :=
  fun i p ↦ if p ∈ fill X Q i then some (X.buffer i) else Z i p

lemma fill_source (H : BufferChoice X Y Z g Q) (i : ι) :
    fill X Q i ⊆ B i := by
  apply union_subset (X.fixed_sub i)
  exact fun p hp ↦ X.base_sub i (H.subset i hp).1.1

lemma q_sub (H : BufferChoice X Y Z g Q) (i : ι) :
    Q i ⊆ X.base i ∩ {p | Z i p = none} :=
  fun _ hp ↦ ⟨(H.subset i hp).1.1,(H.subset i hp).1.2.1⟩

lemma q_bound (H : BufferChoice X Y Z g Q) (i : ι) : k*(Q i).ncard ≤ 2*n := by
  have hq : (Q i).ncard ≤ X.size (X.buffer i) := by have := H.size i; omega
  exact (Nat.mul_le_mul_left _ hq).trans (size_upper X _)

lemma fill_none (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    {i : ι} {p : β} (hp : p ∈ fill X Q i) : Z i p = none := by
  rcases hp with hp|hp
  · by_contra hn
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hn
    exact (X.eligible_sub i (ha.allowed i p s hs).1).2 hp
  · exact (q_sub X Y H i hp).2

lemma augment_allowed (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (i : ι) (p : β) (s : Block L h) (hz : augment X Z Q i p = some s) :
    p ∈ B i ∧ s ∉ X.passive i ∧
      (flexible X Y.S p s ∨ (s = X.buffer i ∧ p ∈ X.fixed i)) := by
  unfold augment at hz
  split at hz
  · rename_i hp
    have he := Option.some.inj hz
    subst s
    refine ⟨fill_source X Y H i hp,fun h ↦ (X.passive_iff _ _ |>.mp h).1 rfl,?_⟩
    rcases hp with hp|hp
    · exact Or.inr ⟨rfl,hp⟩
    · exact Or.inl (H.subset i hp).1.2.2
  · obtain ⟨hp,hs,hf⟩ := ha.allowed i p s hz
    exact ⟨X.base_sub i (X.eligible_sub i hp),fun h ↦ (X.passive_iff _ _ |>.mp h).2 hs,
      Or.inl hf⟩

lemma free_eq (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (i : ι) (s : Block L h) (hs : s ∈ X.free i) :
    placed B (augment X Z Q) i s = placed B Z i s := by
  have hne : X.buffer i ≠ s := fun he ↦ X.buffer_not_free i (he.symm ▸ hs)
  ext p
  by_cases hp : p ∈ fill X Q i
  · simp [placed,augment,hp,hne,fill_none X Y ha H hp]
  · simp [placed,augment,hp]

lemma buffer_eq (ha : Active X Y Z) (H : BufferChoice X Y Z g Q) (i : ι) :
    placed B (augment X Z Q) i (X.buffer i) = fill X Q i := by
  ext p
  constructor
  · rintro ⟨_,hz⟩
    by_contra hp
    rw [augment,if_neg hp] at hz
    exact X.buffer_not_free i (ha.allowed i p _ hz).2.1
  · exact fun hp ↦ ⟨fill_source X Y H i hp,by rw [augment,if_pos hp]⟩

lemma augment_count (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (i : ι) (s : Block L h) (hs : s ∉ X.passive i) :
    (placed B (augment X Z Q) i s).ncard = X.size s := by
  by_cases hb : s = X.buffer i
  · subst s
    have hd : Disjoint (X.fixed i) (Q i) :=
      Set.disjoint_left.mpr fun _ hf hq ↦ (q_sub X Y H i hq).1.2 hf
    rw [buffer_eq X Y ha H,fill,ncard_union_eq hd,H.size i]
  · have hf : s ∈ X.free i := by
      by_contra h
      exact hs ((X.passive_iff _ _).mpr ⟨hb,h⟩)
    rw [free_eq X Y ha H i s hf]
    exact ha.count i s hf

lemma augment_inside (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (i : ι) (s : Block L h) (hs : s ∈ X.free i) :
    placed B (augment X Z Q) i s ⊆ X.F s.1.1 := by
  rw [free_eq X Y ha H i s hs]
  intro p hp
  have hu := (ha.allowed i p s hp.2).1
  rw [X.eligible_eq (show i ∈ X.A s.1.1 from hs)] at hu
  exact hu.1.2

lemma augment_spread (ha : Active X Y Z) (H : BufferChoice X Y Z g Q) :
    cutGoal X Y (augment X Z Q) := by
  intro s G hg hf hv
  refine (ha.spread s G hg hf hv).trans_eq ?_
  unfold outside
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : i ∈ X.A s.1.1 := mem_toFinset.mp hi
  simp only [free_eq X Y ha H i s h]

lemma remainder_eq (Z : Action β ι L h) (Q : ι → Set β) (i : ι) :
    remainder B (augment X Z Q) i = (X.base i ∩ {p | Z i p = none}) \ Q i := by
  ext p
  by_cases hf : p ∈ X.fixed i <;> by_cases hq : p ∈ Q i <;>
    simp [remainder,augment,fill,Config.base,hf,hq]

lemma augment_steady (ha : Active X Y Z) (H : BufferChoice X Y Z g Q) (i : ι) :
    X.steady Y.w i (remainder B (augment X Z Q) i) (tol n k L 160) := by
  rw [remainder_eq]
  have h₁ := q_sub X Y H i
  have h₂ : ((Q i).ncard:ℝ) ≤ 2*(n:ℝ)/k := by
    rw [le_div_iff₀ X.par.rkp,mul_comm]
    exact_mod_cast q_bound X Y H i
  exact steady_mono X Y (steady_diff X Y h₁ (ha.steady i)
    (steady_small X Y (h₁.trans inter_subset_left) h₂)) (tol_buffer X.par)

lemma augment_pair (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (i : ι) (s t : Block L h) :
    n ≤ L^6 * {p ∈ remainder B (augment X Z Q) i |
      flexible X Y.S p s ∧ flexible X Y.S p t}.ncard := by
  rw [remainder_eq]
  let T := {p ∈ X.base i | Z i p = none ∧ flexible X Y.S p s ∧ flexible X Y.S p t}
  refine pair_left X.par (ha.pair i s t) (q_bound X Y H i) ?_
  refine le_trans (ncard_le_ncard_diff_add_ncard T (Q i)) (Nat.add_le_add_right ?_ _)
  refine ncard_le_ncard ?_
  exact fun _ hp ↦ ⟨⟨⟨hp.1.1,hp.1.2.1⟩,hp.2⟩,hp.1.2.2⟩

end Rota.Full.Pick
