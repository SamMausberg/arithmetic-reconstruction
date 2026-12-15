import Arithmetic.Bases.Types.RotaRepeatRank

/-! Completing a covered prefix by labelled copies of one basis. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

lemma eq_each (f : ι → ℕ) (h : ∀ i, f i ≤ l) (hs : Fintype.card ι * l ≤ ∑ i, f i) :
    ∀ i, f i = l := by
  have h' (i : ι) (_ : i ∈ univ) : f i ≤ l := h i
  have hh : (∑ i, f i) = ∑ _ : ι, l :=
    (sum_le_sum h').antisymm (by simpa using hs)
  exact fun i ↦ (sum_eq_sum_iff_of_le h').mp hh i (mem_univ i)

lemma Covers.full (h : Covers R n P s) (hr : Bound R n)
    (hs : Fintype.card ι = s+t) (hl : Fintype.card ι * l = n*t)
    (hb : l ≤ n) (hq : ∀ i, (P i).card ≤ n-l) : ∀ i, R (P i) = n-l := by
  have hw := h ∅
  simp only [Rank.contract_apply,empty_union,Rank.val_empty,Nat.sub_zero] at hw
  apply eq_each _ (fun i ↦ (hr.cap _).trans (hq i))
  have hm : Fintype.card ι * (n-l) + Fintype.card ι * l = Fintype.card ι * n := by
    rw [← mul_add,Nat.sub_add_cancel hb]
  rw [hl, show Fintype.card ι * n = s*n + t*n by rw [hs,add_mul]] at hm
  rw [mul_comm n t] at hm
  omega

private lemma copies_freq (g : α × Fin t → ι) (A : Finset α)
    (S : ι → Finset (α × Fin t))
    (hs : ∀ i, S i = Rank.cell (A ×ˢ univ) g i)
    (hi : ∀ i, Set.InjOn (Prod.fst : α × Fin t → α) ↑(S i))
    (x : α) (hx : x ∈ A) : freq (fun i ↦ (S i).image Prod.fst) x = t := by
  have h (i : ι) : (if x ∈ (S i).image Prod.fst then 1 else 0) =
      (univ.filter fun p : Fin t ↦ g (x,p) = i).card := by
    have hp (p : Fin t) : (x,p) ∈ S i ↔ g (x,p) = i := by simp [hs,hx]
    by_cases hm : x ∈ (S i).image Prod.fst
    · rw [if_pos hm]
      obtain ⟨⟨x,p⟩,hp',rfl⟩ := mem_image.mp hm
      symm
      apply card_eq_one.mpr
      refine ⟨p, ?_⟩
      ext q
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hq
        exact (Prod.mk.inj (hi i ((hp q).mpr hq) hp' rfl)).2
      · rintro rfl
        exact (hp _).mp hp'
    · rw [if_neg hm]
      symm
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun p hp' ↦
        hm (mem_image.mpr ⟨(x,p),(hp p).mpr (mem_filter.mp hp').2,rfl⟩)
  unfold freq
  simp_rw [h]
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
    sum_fiberwise (univ : Finset (Fin t)) (fun p ↦ g (x,p)) (fun _ ↦ (1 : ℕ))

lemma complete [Nonempty ι] (hr : Bound R n) (hB : Basis R n B)
    (h : Covers R n P s) (hs : Fintype.card ι = s+t)
    (hl : Fintype.card ι * l = n*t) (hb : l ≤ n)
    (hq : ∀ i, (P i).card ≤ n-l) :
    ∃ Q, Profile B Q t l ∧ ∀ i, R (P i ∪ Q i) = n := by
  have hp := h.full hr hs hl hb hq
  let I := B ×ˢ (univ : Finset (Fin t))
  let U (i : ι) := (R.contract (P i)).expand (fun p : α × Fin t ↦ {p.1})
  have hu (i : ι) (S : Finset (α × Fin t)) :
      U i S + (n-l) = R (P i ∪ S.image Prod.fst) := by
    simp only [U,Rank.expand_apply,biUnion_singleton]
    rw [← hp i,Rank.contract_add]
  have hc : Rank.Capacity U I := by
    intro S hS
    let X := S.image Prod.fst
    have hX : X ⊆ B := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (hS hp)).1
    have hsx : S.card ≤ X.card * t := by
      have hu' : S ⊆ X ×ˢ (univ : Finset (Fin t)) :=
        fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
      simpa using card_le_card hu'
    have hx := hB.subrank hr hX
    have hf := h X
    rw [hx] at hf
    have ha (i : ι) : U i S + (n-l) = R.contract X (P i) + X.card := by
      rw [hu,← hx,Rank.contract_add,union_comm]
    have hz := sum_congr (s₁ := univ) rfl (fun i _ ↦ ha i)
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at hz
    have hv : Fintype.card ι * (n-l) = s*n := by
      have ht : Fintype.card ι * (n-l) + n*t = Fintype.card ι * n := by
        rw [← hl,← mul_add,Nat.sub_add_cancel hb]
      rw [show Fintype.card ι * n = s*n + t*n by rw [hs,add_mul],mul_comm n t] at ht
      omega
    have hh : s * (n-X.card) + s*X.card = s*n := by
      rw [← mul_add,Nat.sub_add_cancel (by rw [← hx]; exact hr.top _)]
    rw [hv,hs,add_mul,mul_comm t] at hz
    omega
  obtain ⟨g,hg⟩ := Rank.partition hc
  let S := Rank.cell I g
  let Q (i : ι) := (S i).image Prod.fst
  have h1 (i : ι) : (S i).card + (n-l) ≤ R (P i ∪ Q i) :=
    (Nat.add_le_add_right (hg i _ Subset.rfl) _).trans_eq (hu i (S i))
  have h2 (i : ι) : (S i).card ≤ l := by
    have hh := (h1 i).trans (hr.top _)
    omega
  have hsum : (∑ i, (S i).card) = n*t := by
    have htr : I.card = n*t := by simp [I,hB.size]
    rw [← htr]
    simpa [S,Rank.cell] using sum_fiberwise I g (fun _ ↦ (1 : ℕ))
  have h3 := eq_each _ h2 ((hl.trans hsum.symm).le)
  have h4 (i : ι) : (Q i).card = (S i).card := by
    refine (show (Q i).card ≤ (S i).card from card_image_le).antisymm ?_
    have hv := (h1 i).trans (hr.union _ _)
    rw [hp] at hv
    omega
  refine ⟨Q,⟨?_,fun i ↦ (h4 i).trans (h3 i),
    copies_freq g B S (fun _ ↦ rfl) (fun i ↦ card_image_iff.mp (h4 i))⟩,?_⟩
  · intro i x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (Rank.mem_cell.mp hp).1).1
  · intro i
    refine (hr.top _).antisymm ?_
    have hh := h1 i
    rw [h3] at hh
    omega

end Rota.Repeat
