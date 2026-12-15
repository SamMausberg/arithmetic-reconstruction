import Arithmetic.Bases.Types.RotaRepeatComplete
import Arithmetic.Bases.Types.RotaRepeatRows

/-!
# Completion with unequal column deficits

A version of the repeated-basis completion criterion in which columns
need different numbers of elements. The fibre count follows the
uniform completion proof in RotaRepeatComplete.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Sage
open Binary Repeat

variable {α ι : Type*} [DecidableEq α] [Fintype ι]
    {R : Rank α} {A B : Finset α} {P : ι → Finset α}
    {n s t : ℕ}

structure Allocation (A : Finset α) (P : ι → Finset α) (t : ℕ) (w : ι → ℕ) : Prop where
  sub : ∀ i, P i ⊆ A
  size : ∀ i, (P i).card = w i * t
  count : ∀ x ∈ A, freq P x = t

lemma pointwise {f g : ι → ℕ} (h : ∀ i, f i ≤ g i) (hs : (∑ i, g i) ≤ ∑ i, f i) :
    ∀ i, f i = g i := by
  have hh : ∀ i ∈ univ, f i ≤ g i := fun i _ ↦ h i
  exact fun i ↦ (sum_eq_sum_iff_of_le hh).mp ((sum_le_sum hh).antisymm hs) i (mem_univ i)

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

lemma complete_restricted [Nonempty ι] (hr : Bound R n) (hB : Basis R n B)
    (h : ∀ F ⊆ B, s * (n - R F) ≤ ∑ j, (R.contract F) (P j)) (hs : Fintype.card ι = s+t)
    {w : ι → ℕ} (hw : ∑ i, w i = n*t) (hq : ∀ i, (P i).card + w i ≤ n) :
    ∃ Q : ι → Finset α, ((∀ i, Q i ⊆ B) ∧ (∀ i, (Q i).card = w i) ∧ (∀ x ∈ B, freq Q x = t)) ∧ ∀ i, R (P i ∪ Q i) = n := by
  have hs0 := h ∅ (empty_subset _)
  simp only [Rank.contract_apply, empty_union, Rank.val_empty, Nat.sub_zero] at hs0
  have hsum : (∑ i, w i) = n*t := hw
  have hn : Fintype.card ι * n = s*n + n*t := by rw [hs,add_mul,mul_comm t]
  have hc (i : ι) : R (P i) + w i ≤ n :=
    (Nat.add_le_add_right (hr.cap _) _).trans (hq i)
  have hp (i : ι) : R (P i) + w i = n := by
    apply pointwise (g := fun _ ↦ n) hc _ i
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,hsum,hn]
    omega
  have hv : (∑ i, R (P i)) = s*n := by
    have he := sum_congr (s₁ := univ) rfl (fun i _ ↦ hp i)
    rw [sum_add_distrib, hsum, sum_const, card_univ, smul_eq_mul, hn] at he
    omega
  let I := B ×ˢ (univ : Finset (Fin t))
  let U (i : ι) := (R.contract (P i)).expand (fun p : α × Fin t ↦ {p.1})
  have hu (i : ι) (S : Finset (α × Fin t)) :
      U i S + R (P i) = R (P i ∪ S.image Prod.fst) := by
    simp only [U,Rank.expand_apply,biUnion_singleton]
    rw [Rank.contract_add]
  have hcap : Rank.Capacity U I := by
    intro S hS
    let X := S.image Prod.fst
    have hX : X ⊆ B := by
      intro x hx
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (hS hp')).1
    have hsx : S.card ≤ X.card * t := by
      have hu' : S ⊆ X ×ˢ (univ : Finset (Fin t)) :=
        fun p hp' ↦ mem_product.mpr ⟨mem_image_of_mem _ hp',mem_univ _⟩
      simpa using card_le_card hu'
    have hx := hB.subrank hr hX
    have hf := h X hX
    rw [hx] at hf
    have ha (i : ι) : U i S + R (P i) = R.contract X (P i) + X.card := by
      rw [hu,← hx,Rank.contract_add,union_comm]
    have hz := sum_congr (s₁ := univ) rfl (fun i _ ↦ ha i)
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hz
    have hh : s * (n-X.card) + s*X.card = s*n := by
      rw [← mul_add,Nat.sub_add_cancel (by rw [← hx]; exact hr.top _)]
    rw [hv,hs,add_mul,mul_comm t] at hz
    omega
  obtain ⟨g,hg⟩ := Rank.partition hcap
  let S := Rank.cell I g
  let Q (i : ι) := (S i).image Prod.fst
  have h1 (i : ι) : (S i).card + R (P i) ≤ R (P i ∪ Q i) :=
    (Nat.add_le_add_right (hg i _ Subset.rfl) _).trans_eq (hu i (S i))
  have h2 (i : ι) : (S i).card ≤ w i := by
    have hh := (h1 i).trans (hr.top _)
    have := hp i
    omega
  have hs' : (∑ i, (S i).card) = n*t := by
    have htr : I.card = n*t := by simp [I,hB.size]
    rw [← htr]
    simpa [S,Rank.cell] using sum_fiberwise I g (fun _ ↦ (1 : ℕ))
  have h3 := pointwise h2 (hsum.trans hs'.symm).le
  have h4 (i : ι) : (Q i).card = (S i).card := by
    refine (show (Q i).card ≤ (S i).card from card_image_le).antisymm ?_
    have hh := (h1 i).trans (hr.union _ _)
    omega
  refine ⟨Q,⟨?_,fun i ↦ (h4 i).trans (h3 i),
    copies_freq g B S (fun _ ↦ rfl) (fun i ↦ card_image_iff.mp (h4 i))⟩,?_⟩
  · intro i x hx
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (Rank.mem_cell.mp hp').1).1
  · intro i
    refine (hr.top _).antisymm ?_
    have hh := h1 i
    have := hp i
    rw [h3] at hh
    omega

lemma complete_slots [Nonempty ι] (hr : Bound R n) (hB : Basis R n B)
    (h : Covers R n P s) (hs : Fintype.card ι = s+t)
    {w : ι → ℕ} (hw : ∑ i, w i = n*t) (hq : ∀ i, (P i).card + w i ≤ n) :
    ∃ Q : ι → Finset α, ((∀ i, Q i ⊆ B) ∧ (∀ i, (Q i).card = w i) ∧ (∀ x ∈ B, freq Q x = t)) ∧ ∀ i, R (P i ∪ Q i) = n := by
  exact complete_restricted hr hB (fun F _ ↦ h F) hs hw hq

lemma complete_variable [Nonempty ι] (hr : Bound R n) (hB : Basis R n B)
    (h : Covers R n P s) (hs : Fintype.card ι = s+t)
    {w : ι → ℕ} (hw : ∑ i, w i = n) (hq : ∀ i, (P i).card + w i * t ≤ n) :
    ∃ Q, Allocation B Q t w ∧ ∀ i, R (P i ∪ Q i) = n := by
  obtain ⟨Q,⟨hsub,hsize,hfreq⟩,hfull⟩ := complete_slots hr hB h hs
    (w := fun i ↦ w i * t) (by rw [← sum_mul,hw]) hq
  exact ⟨Q,⟨hsub,hsize,hfreq⟩,hfull⟩

end Rota.Sage
