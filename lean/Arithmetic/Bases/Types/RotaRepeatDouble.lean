import Arithmetic.Bases.Types.RotaRepeatProfile
import Arithmetic.Bases.Types.RotaRepeatComplete

/-! Split each union over two columns and keep the labelled intersection. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

lemma empty_profile (A : Finset α) (ι : Type*) [Fintype ι] :
    Profile A (fun _ : ι ↦ ∅) 0 0 :=
  ⟨fun _ ↦ empty_subset _,fun _ ↦ rfl, fun _ _ ↦ by simp [freq]⟩

lemma empty_cover (R : Rank α) (n : ℕ) (ι : Type*) [Fintype ι] :
    Covers R n (fun _ : ι ↦ ∅) 0 := fun _ ↦ by simp

private lemma split_pair (h : X ⊆ Y) (hl : X.card + Y.card = 2*l) :
    ∃ W : Bool → Finset α, (∀ b, (W b).card = l) ∧
      W true ∪ W false = Y ∧ W true ∩ W false = X := by
  have hc := card_sdiff_add_card_eq_card h
  obtain ⟨Z,hz,hz'⟩ := exists_subset_card_eq (s := Y \ X) (n := l-X.card)
    (by omega)
  let W (b : Bool) := if b then X ∪ Z else Y \ Z
  have hyz : Z ⊆ Y := hz.trans sdiff_subset
  have hd : Disjoint X Z :=
    disjoint_left.mpr (fun x hx h' ↦ (mem_sdiff.mp (hz h')).2 hx)
  refine ⟨W,?_,?_,?_⟩
  · rintro (_|_)
    · have := card_sdiff_add_card_eq_card hyz
      simp [W]
      omega
    · simp [W,card_union_of_disjoint hd]; omega
  · ext x
    have ha := @h x
    have hb := @hyz x
    simp [W]; tauto
  · ext x
    have ha := @h x
    have hb := @hyz x
    have hc : x ∈ Z → x ∉ X := fun he ↦ (mem_sdiff.mp (hz he)).2
    simp [W]; tauto

lemma Profile.double (hp : Profile A P v l) (hq : Profile A Q u s)
    (hqp : ∀ i, Q i ⊆ P i) (hc : v+u = a) (hl : s+l = 2*b) :
    ∃ V : ι × Bool → Finset α, Profile A V a b ∧
      (∀ i, V (i,true) ∪ V (i,false) = P i) ∧ ∀ i j, Q i ⊆ V (i,j) := by
  choose W hsize hu hi using fun i ↦ split_pair (hqp i)
    (show (Q i).card + (P i).card = 2*b by rw [hq.size,hp.size,hl])
  let V (j : ι × Bool) := W j.1 j.2
  refine ⟨V,⟨?_,fun _ ↦ hsize _ _,?_⟩,hu,?_⟩
  · rintro ⟨i,j⟩ x hx
    apply hp.sub i
    rw [← hu i]
    cases j
    · exact mem_union_right _ hx
    · exact mem_union_left _ hx
  · intro x hx
    rw [← hc,← hp.count x hx,← hq.count x hx,freq,Fintype.sum_prod_type,freq,freq,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool,← hu i,← hi i]
    simp only [V,mem_union,mem_inter]
    by_cases h₁ : x ∈ W i true <;> by_cases h₂ : x ∈ W i false <;> simp [h₁,h₂]
  · intro i j
    rw [← hi i]
    cases j
    · exact inter_subset_right
    · exact inter_subset_left

lemma Profile.halve (hp : Profile A P a (2*b)) :
    ∃ V : ι × Bool → Finset α, Profile A V a b ∧ ∀ i, V (i,true) ∪ V (i,false) = P i := by
  obtain ⟨V,hv,hu,_⟩ := hp.double (empty_profile A ι)
    (fun _ ↦ empty_subset _) (Nat.add_zero _) (Nat.zero_add _)
  exact ⟨V,hv,hu⟩

lemma Profile.doubled (hp : Profile A P a l) :
    Profile A (fun j : ι × Bool ↦ P j.1) (2*a) l := by
  refine ⟨fun _ ↦ hp.sub _,fun _ ↦ hp.size _,?_⟩
  intro x hx
  rw [freq,Fintype.sum_prod_type,← hp.count x hx,freq,two_mul,← sum_add_distrib]
  simp_rw [Fintype.sum_bool]

/-- The two-type form of multiple symmetric exchange. The first basis can
be split before the second one is seen. -/
lemma half_mix (hr : Bound R (2*n)) (ha : Basis R (2*n) A) (hb : Basis R (2*n) B) :
    ∃ U V : Bool → Finset α, Profile A U 1 n ∧ Profile B V 1 n ∧
      ∀ i, R (U i ∪ V i) = 2*n := by
  obtain ⟨U,hu⟩ := regular_profile Bool (s := n) (u := 1)
    (show A.card = n * Fintype.card Bool by simp [ha.size,Nat.mul_comm]) (by decide)
  rw [mul_one] at hu
  obtain ⟨V,hv,hfull⟩ := complete (t := 1) (l := n) hr hb (hu.covers hr ha)
    (by decide) (by simp) (by omega) (fun i ↦ by rw [hu.size]; omega)
  exact ⟨U,V,hu,hv,hfull⟩

end Rota.Repeat
