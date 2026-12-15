import Arithmetic.Bases.RepeatedPoints.RotaFullMoveLayout

/-!
# Passing the spread bound to occurrence labels

Every common point occurs in each fixed column of the block. Intersecting
the projection of an arbitrary screen with F loses at least as many ranks
as the original screen, because the fixed part spans modulo F.
-/
noncomputable section
open scoped Classical
namespace Rota.Full.Move

open Set Matroid Girth Girth.Pivot Girth.Route

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β} {T : ι → Set β}
    {n d b : ℕ} {A C : Set ι} {F : Set β} {p : ι × ι → β} {Y : ι → ι → ι × ι}
    {i j k l : ι}

def Spread (M : Matroid β) (T : ι → Set β) (d b : ℕ) (A : Set ι) (F : Set β) : Prop :=
  ∀ G, Closed M G → G ⊆ F → common T b ∩ F ⊆ G →
    10^8*b*min (10*d) (rk M F - rk M G) ≤ Rota.Full.outside T A G

omit [Fintype β] in
lemma width_pos (hm : Mobile M T n d b A F) : 0 < b := by
  have := hm.pos
  have := hm.many
  have := hm.few
  omega

namespace Pad
variable (h : Pad M T A C F p b)
include h

omit [Fintype β] in
lemma present (hm : Mobile M T n d b A F) (hj : j ∈ C) :
    common T b ⊆ (fun r ↦ p (r,j)) '' Aᶜ := by
  intro x hx
  let D := {i | x ∈ T i}
  have hd : D.ncard = b := hx
  have hu : D ⊆ Aᶜ := by
    intro i hi ha
    have hv : 10^6*freq T x ≤ b := hm.active i ha hi
    change freq T x = b at hx
    have := width_pos hm
    omega
  have he : ∀ i ∈ D, ∃ l ∈ C, p (i,l) = x := by
    intro i hi
    change x ∈ T i at hi
    rw [← h.onto] at hi
    exact hi
  letI : Nonempty ι := ⟨j⟩
  choose! f hf hp using he
  have hinj : Set.InjOn f D := by
    intro i hi k hk e
    have hpk : p (k,f i) = x := by rw [e]; exact hp k hk
    exact h.static (f i) (hf i hi) (hu hi) (hu hk) ((hp i hi).trans hpk.symm)
  have hg : f '' D = C := Set.eq_of_subset_of_ncard_le
    (Set.image_subset_iff.mpr hf) (by rw [Set.ncard_image_of_injOn hinj,hd,h.cols])
  obtain ⟨i,hi,e⟩ := hg.symm.subset hj
  exact ⟨i,hu hi,(congrArg (fun l ↦ p (i,l)) e).symm.trans (hp i hi)⟩

omit [Fintype β] in
lemma physical (hm : Mobile M T n d b A F) (H : Set (ι × ι)) :
    Rota.Full.outside T A (F ∩ M.closure (p '' H)) ≤ (A ×ˢ C \ H).ncard := by
  let R (i j : ι) := i ∈ A ∧ j ∈ C ∧ (i,j) ∉ H
  have hc : (A ×ˢ C \ H).ncard = ∑ i, {j | R i j}.ncard := by
    have he : A ×ˢ C \ H = {u : ι × ι | R u.1 u.2} := by
      ext u
      simp [R,and_assoc]
    rw [he]
    exact count_prod R
  rw [hc]
  unfold Rota.Full.outside
  refine le_trans (Finset.sum_le_sum (s := A.toFinset)
    (g := fun i ↦ {j | R i j}.ncard) ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  intro i hi
  have ha := Set.mem_toFinset.mp hi
  have hsub : T i \ (F ∩ M.closure (p '' H)) ⊆ (fun j ↦ p (i,j)) '' {j | R i j} := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (h.onto i).symm.subset hx.1
    refine ⟨j,⟨ha,hj,?_⟩,rfl⟩
    intro hm'
    exact hx.2 ⟨hm.inside i ha hx.1,M.mem_closure_of_mem (Set.mem_image_of_mem p hm')
      (by simp [hm.ground])⟩
  exact (Set.ncard_le_ncard hsub).trans Set.ncard_image_le

lemma supply (hm : Mobile M T n d b A F) (hs : Spread M T d b A F)
    (j : ι) (hj : j ∈ C) (H : Set (ι × ι))
    (hf : ∀ i, frozen A C i j → board i j ∈ H) :
    10^8*b*min (10*d) (n - rk (M.comap p) H) ≤ (A ×ˢ C \ H).ncard := by
  let U := M.closure (p '' H)
  let D := (fun i ↦ p (i,j)) '' Aᶜ
  have hu : D ⊆ U := by
    rintro _ ⟨i,hi,rfl⟩
    exact M.mem_closure_of_mem (Set.mem_image_of_mem p (hf i (fun e ↦ hi e.1)))
      (by simp [hm.ground])
  have hfull : rk M (F ∪ U) = n := by
    have he : M.closure (F ∪ U) = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _)
        ((h.cover j hj).symm.subset.trans (M.closure_mono (Set.union_subset_union_right F hu)))
    rw [← rk_closure M _,he,rk,Matroid.eRk_univ_eq,hm.rank,ENat.toNat_coe]
  have hr : rk (M.comap p) H = rk M U := by
    unfold U
    rw [rk_closure]
    simp only [rk,M.eRk_comap]
  have hle : n - rk (M.comap p) H ≤ rk M F - rk M (F ∩ U) := by
    have := Power.submodular M F U
    omega
  have hcommon : common T b ∩ F ⊆ F ∩ U :=
    fun _ hx ↦ ⟨hx.2,hu (h.present hm hj hx.1)⟩
  exact (Nat.mul_le_mul_left _ (min_le_min le_rfl hle)).trans
    ((hs _ (closed_inter hm.ground hm.flat (closed_closure _ _)) Set.inter_subset_left
      hcommon).trans (h.physical hm H))

lemma top_rank (hm : Mobile M T n d b A F) (hs : Spread M T d b A F) :
    rk (M.comap p) Set.univ = n := by
  have hb := width_pos hm
  obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite C)).mp (h.cols.symm ▸ hb)
  have hu := h.supply hm hs j hj Set.univ (fun _ _ ↦ Set.mem_univ _)
  rw [Set.diff_univ,Set.ncard_empty] at hu
  have ht : rk (M.comap p) Set.univ ≤ n := by
    have h₁ := rk_mono M (Set.subset_univ (p '' Set.univ))
    rw [show rk M Set.univ = n from
      by rw [rk,Matroid.eRk_univ_eq,hm.rank,ENat.toNat_coe]] at h₁
    simpa only [rk,M.eRk_comap] using h₁
  by_contra hn
  have hp : 0 < n - rk (M.comap p) Set.univ := by omega
  have hd := hm.pos
  exact hu.not_gt (Nat.mul_pos (Nat.mul_pos (by decide) hb)
    (lt_min (Nat.mul_pos (by decide) hd) hp))

end Pad
end Rota.Full.Move
