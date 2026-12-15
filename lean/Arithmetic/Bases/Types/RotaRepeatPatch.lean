import Arithmetic.Bases.Types.RotaRepeatMixed

/-! Joining covered groups and forming a group of four columns. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

lemma freq_elim (P : ι → Finset α) (Q : κ → Finset α) (x : α) :
    freq (Sum.elim P Q) x = freq P x + freq Q x := by
  unfold freq
  rw [Fintype.sum_sum_type]
  rfl

lemma Profile.indicator (h : Profile A P t l) (x : α) :
    freq P x = if x ∈ A then t else 0 := by
  by_cases hx : x ∈ A
  · simp [hx,h.count x hx]
  · have hh (i : ι) : x ∉ P i := fun he ↦ hx (h.sub i he)
    simp [freq,hx,hh]

lemma Profile.append {T : κ → Finset α} (h : Profile A P t l) (h' : Profile A T u l) :
    Profile A (Sum.elim P T) (t+u) l := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · exact h.sub i
    · exact h'.sub i
  · rintro (i|i)
    · exact h.size i
    · exact h'.size i
  · intro x hx
    rw [freq_elim,h.count _ hx,h'.count _ hx]

lemma Profile.join {U : Bool → Finset α} {T : κ → Finset α}
    (h : Profile A U 1 n) (hP : Profile (U true) P t l)
    (hT : Profile (U false) T t l) :
    Profile A (Sum.elim P T) t l := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · exact (hP.sub i).trans (h.sub _)
    · exact (hT.sub i).trans (h.sub _)
  · rintro (i|i)
    · exact hP.size i
    · exact hT.size i
  · intro x hx
    rw [freq_elim,hP.indicator,hT.indicator]
    have hh := h.count x hx
    rw [freq,Fintype.sum_bool] at hh
    by_cases ht : x ∈ U true <;> by_cases hf : x ∈ U false <;> simp_all

def covered3 (R : Rank α) (n t : ℕ) (X Y Z : ι → Finset α) : Prop :=
  Covers R n (fun i ↦ X i ∪ Y i ∪ Z i) t

lemma covered3.append {X' Y' Z' : κ → Finset α} {X Y Z : ι → Finset α}
    (h : covered3 R n t X Y Z) (h' : covered3 R n u X' Y' Z') :
    covered3 R n (t+u) (Sum.elim X X') (Sum.elim Y Y') (Sum.elim Z Z') := by
  intro F
  rw [Fintype.sum_sum_type,add_mul]
  exact Nat.add_le_add (h F) (h' F)

lemma covered3.last {X Y Z : ι → Finset α} (h : covered3 R n t X Y Z) :
    covered3 R n t X Z Y := by
  unfold covered3 at *
  simpa only [union_right_comm (X _) (Z _) (Y _)] using h

lemma covered3.turn {X Y Z : ι → Finset α} (h : covered3 R n t X Y Z) :
    covered3 R n t Z X Y := by
  unfold covered3 at *
  simpa only [union_assoc (Z _),union_comm (Z _) (X _ ∪ Y _)] using h

/-- Two halves of a mixed basis and one free type. -/
lemma quartet (hr : Bound R (4*m))
    (ha : A.card = 2*m) (hb : B.card = 2*m)
    (hab : R (A ∪ B) = 4*m) (hc : Basis R (4*m) C) :
    ∃ U V W : Bool × Bool → Finset α, Profile A U 2 m ∧ Profile B V 2 m ∧
      Profile C W 1 m ∧ covered3 R (4*m) 3 U V W := by
  obtain ⟨X,hX⟩ := regular_profile Bool (s := m) (u := 1)
    (show A.card = m * Fintype.card Bool by simp [ha,Nat.mul_comm]) (by decide)
  obtain ⟨Y,hY⟩ := regular_profile Bool (s := m) (u := 1)
    (show B.card = m * Fintype.card Bool by simp [hb,Nat.mul_comm]) (by decide)
  rw [mul_one] at hX hY
  let J (i : Bool) := X i ∪ Y i
  have hJ : Covers R (4*m) J 1 := by
    intro F
    rw [← rank_project hab hr F]
    refine rank_cover _ ?_
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [← hX.count x hx]; exact freq_mono (fun _ ↦ subset_union_left) _
    · rw [← hY.count x hx]; exact freq_mono (fun _ ↦ subset_union_right) _
  obtain ⟨T,hT,hfull⟩ := complete (t := 1) (l := 2*m) hr hc hJ
    (by decide) (by simp;omega) (by omega)
    (fun i ↦ (card_union_le _ _).trans (by rw [hX.size,hY.size]; omega))
  obtain ⟨W,hW,hW'⟩ := hT.halve
  refine ⟨_,_,W,hX.doubled,hY.doubled,hW,?_⟩
  change Covers R (4*m) (fun i : Bool × Bool ↦ J i.1 ∪ W i) (Fintype.card Bool+1)
  refine pair_cover hr hJ _ (fun _ _ ↦ subset_union_left) ?_
  intro i
  rw [union_union_union_comm,union_idempotent,hW',hfull]

def Patch (R : Rank α) (m t : ℕ) (A B C : Finset α) : Prop :=
  ∃ X Y Z : Fin (4*t) → Finset α,
    Profile A X t m ∧ Profile B Y t m ∧ Profile C Z t m ∧ covered3 R (4*m) (3*t) X Y Z

lemma patch_of (hi : Fintype.card ι = 4*t) {X Y Z : ι → Finset α}
    (hx : Profile A X t m) (hy : Profile B Y t m) (hz : Profile C Z t m)
    (hc : covered3 R (4*m) (3*t) X Y Z) :
    Patch R m t A B C := by
  let e : Fin (4*t) ≃ ι := Fintype.equivOfCardEq (by simp [hi])
  exact ⟨_,_,_,hx.reindex e,hy.reindex e,hz.reindex e,Covers.reindex hc e⟩

lemma Patch.append (h : Patch R m t A B C) (h' : Patch R m u A B C) :
    Patch R m (t+u) A B C := by
  obtain ⟨X,Y,Z,hx,hy,hz,hc⟩ := h
  obtain ⟨X',Y',Z',hx',hy',hz',hc'⟩ := h'
  exact patch_of (by simp [mul_add]) (hx.append hx') (hy.append hy') (hz.append hz')
    (by rw [mul_add]; exact hc.append hc')

end Rota.Repeat
