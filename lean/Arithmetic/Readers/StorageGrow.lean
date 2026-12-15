import Arithmetic.Readers.StorageLoss

/-!
Reducing the number of retained pair coordinates is the same as
enlarging a kernel inside H. At each step there are at most two proper
subspaces to avoid, one per endpoint. This holds over the binary field.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {H P Q R U W : Submodule K V}

/-- The sum of the codimensions minus the codimension of the intersection. -/
def gap (H P Q R : Submodule K V) :=
  (rd H - rd P) + (rd H - rd Q) + (rd H - rd R) - (rd H - rd (P ⊓ Q ⊓ R))

lemma gap12 (H P Q R : Submodule K V) : gap H P Q R = gap H Q P R := by
  unfold gap; rw [inf_comm P Q]; ring

lemma gap23 (H P Q R : Submodule K V) : gap H P Q R = gap H P R Q := by
  unfold gap; rw [inf_right_comm]; ring

lemma gap13 (H P Q R : Submodule K V) : gap H P Q R = gap H R Q P := by
  rw [gap12,gap23,gap12]

lemma two_avoid (hp : P < H) (hq : Q < H) : ∃ x ∈ H, x ∉ P ∧ x ∉ Q := by
  obtain ⟨p,ph,np⟩ := SetLike.exists_of_lt hp
  obtain ⟨q,qh,nq⟩ := SetLike.exists_of_lt hq
  by_cases pq : p ∈ Q
  · by_cases qp : q ∈ P
    · refine ⟨p+q,H.add_mem ph qh,?_,?_⟩
      · exact fun h => np (by simpa using P.sub_mem h qp)
      · exact fun h => nq (by simpa using Q.sub_mem h pq)
    · exact ⟨q,qh,qp,nq⟩
  · exact ⟨p,ph,np,pq⟩

def forbid (H P Q R : Submodule K V) :=
  if P ⊔ Q ⊓ R = H then P else P ⊔ Q ⊓ R

lemma le_forbid (H P Q R : Submodule K V) : P ≤ forbid H P Q R := by
  unfold forbid
  split
  · exact le_rfl
  · exact le_sup_left

lemma forbid_lt (hp : P < H) (h : Q ⊔ R = H) : forbid H P Q R < H := by
  unfold forbid
  split
  · exact hp
  next he => exact lt_of_le_of_ne (sup_le hp.le (inf_le_left.trans (le_sup_left.trans h.le))) he

variable [FiniteDimensional K V]

lemma gap_single (P : Submodule K V) (h : Q ⊔ R = H) :
    gap H P Q R = rd H - rd (P ⊔ Q ⊓ R) := by
  have u := rd_modular Q R
  have v := rd_modular P (Q ⊓ R)
  rw [h] at u
  unfold gap
  rw [inf_assoc]
  linarith only [u,v]

lemma rd_step {x : V} (hx : x ∉ P) : rd (P ⊔ K ∙ x) = rd P + 1 := by
  have h0 : x ≠ 0 := fun e => hx (by rw [e]; exact P.zero_mem)
  have t := rd_modular P (K ∙ x)
  rw [(Submodule.disjoint_span_singleton_of_notMem hx).eq_bot] at t
  unfold rd at *
  simpa only [finrank_bot,finrank_span_singleton h0,Nat.cast_one,Nat.cast_zero,add_zero] using t

lemma gap_step (hp : P ≤ H) (h : Q ⊔ R = H) {x : V}
    (hx : x ∈ H) (hn : x ∉ forbid H P Q R) :
    gap H (P ⊔ K ∙ x) Q R = max 0 (gap H P Q R - 1) := by
  rw [gap_single _ h,gap_single _ h,sup_right_comm]
  have h1 : (K ∙ x) ≤ H := (Submodule.span_singleton_le_iff_mem x H).mpr hx
  by_cases he : P ⊔ Q ⊓ R = H
  · rw [he, sup_eq_left.mpr h1, sub_self]
    norm_num
  · have hs : x ∉ P ⊔ Q ⊓ R := by simpa only [forbid, if_neg he] using hn
    have h2 : P ⊔ Q ⊓ R ≤ H := sup_le hp (inf_le_left.trans (le_sup_left.trans h.le))
    have ht := rd_mono (sup_le h2 h1)
    rw [rd_step hs] at ht ⊢
    rw [max_eq_right (by linarith only [ht])]
    ring

lemma enlarge_one (hp : P < H) (h : Q ⊔ R = H) (k : U ⊔ W = H) :
    ∃ P' : Submodule K V, P ≤ P' ∧ P' ≤ H ∧ rd P' = rd P + 1 ∧
      gap H P' Q R = max 0 (gap H P Q R - 1) ∧
      gap H P' U W = max 0 (gap H P U W - 1) := by
  obtain ⟨x,hx,a,b⟩ := two_avoid (forbid_lt hp h) (forbid_lt hp k)
  refine ⟨P ⊔ K ∙ x,le_sup_left,sup_le hp.le ((Submodule.span_singleton_le_iff_mem x H).mpr hx),
    rd_step (fun e => a (le_forbid H P Q R e)),gap_step hp.le h hx a,gap_step hp.le k hx b⟩

lemma max_step (a : ℝ) : max 0 (max 0 a - 1) = max 0 (a-1) := by
  by_cases h : 0 ≤ a
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h),max_eq_left (by norm_num : (0:ℝ)-1 ≤ 0),
      max_eq_left (by linarith only [h])]

/-- Simultaneous reduction of both endpoint defects by any prescribed
number of lost dimensions, stopping each reduction at zero. -/
theorem enlarge (hp : P ≤ H) (h : Q ⊔ R = H) (k : U ⊔ W = H)
    (n : ℕ) (hn : rd P + n ≤ rd H) :
    ∃ P' : Submodule K V, P ≤ P' ∧ P' ≤ H ∧ rd P' = rd P + n ∧
      gap H P' Q R = max 0 (gap H P Q R - n) ∧
      gap H P' U W = max 0 (gap H P U W - n) := by
  induction n with
  | zero =>
    have a : 0 ≤ gap H P Q R := by
      rw [gap_single _ h]
      exact sub_nonneg.mpr (rd_mono (sup_le hp (inf_le_left.trans (le_sup_left.trans h.le))))
    have b : 0 ≤ gap H P U W := by
      rw [gap_single _ k]
      exact sub_nonneg.mpr (rd_mono (sup_le hp (inf_le_left.trans (le_sup_left.trans k.le))))
    exact ⟨P,le_rfl,hp,by simp [max_eq_right a,max_eq_right b]⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨Y,pY,yH,ry,a,b⟩ := ih (by linarith only [hn])
    have ne : Y ≠ H := fun z => by rw [z] at ry; linarith only [ry,hn]
    obtain ⟨Z,yZ,zH,rz,c,d⟩ := enlarge_one (lt_of_le_of_ne yH ne) h k
    refine ⟨Z,pY.trans yZ,zH,?_,?_,?_⟩
    · rw [rz,ry,Nat.cast_succ,add_assoc]
    · rw [c,a,max_step,Nat.cast_succ,sub_sub]
    · rw [d,b,max_step,Nat.cast_succ,sub_sub]

end ExactStorage
end
