import Arithmetic.Bases.Packing.RotaEnergyCount

/-!
# Two columns for a potential-decreasing exchange
-/
noncomputable section
open scoped Classical
namespace Rota.Energy
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : ι → Finset ι} {r : ℕ} {I J : Finset ι}

def bad (P : ι → Finset ι) (I J : Finset ι) (k r : ℕ) :=
  I.filter fun x ↦ r < k * #(cols P x ∩ J)

lemma bad_bound (P : ι → Finset ι) (I J : Finset ι) (k r : ℕ) :
    #(bad P I J k r)*r ≤ k * incidences P I J := by
  rw [by_rows,mul_sum]
  have he : ∑ _x ∈ bad P I J k r, r ≤ ∑ x ∈ bad P I J k r, k * #(cols P x ∩ J) :=
    sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2.le
  simpa using he.trans (sum_le_sum_of_subset (filter_subset _ _))

lemma Split.badIn (h : Split P r I J) : 8 * #(bad P I Jᶜ 25 r) ≤ 3*r := by
  have hr := h.large
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
  nlinarith only [h.away,bad_bound P I Jᶜ 25 r]

lemma Split.badOut (h : Split P r I J) : 10 * #(bad P Iᶜ J 10 r) ≤ r := by
  have hr := h.large
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
  nlinarith only [h.into,bad_bound P Iᶜ J 10 r]

lemma Split.outer (h : Split P r I J) :
    ∃ l ∈ Jᶜ, 100 * #(P l ∩ I) ≤ r := by
  by_contra! hh
  have he : #(Jᶜ)*r ≤ 100 * incidences P I Jᶜ := by
    unfold incidences
    rw [mul_sum]
    simpa using sum_le_sum (s := Jᶜ) fun j hj ↦ (hh j hj).le
  have hr := h.large
  nlinarith only [he,h.away,Nat.mul_le_mul_right r h.out,Nat.mul_le_mul hr hr]

lemma Split.inner (h : Split P r I J) :
    ∃ j ∈ J, ∃ A : Finset ι, A ⊆ P j ∩ I ∧ r ≤ 5*#A ∧
      (∀ x ∈ A, 25*#(cols P x ∩ Jᶜ) ≤ r) ∧
      (∀ x ∈ A, 34*(r:ℤ)^2 ≤ 100*u P x j) := by
  let D := bad P I Jᶜ 25 r
  let A (j : ι) := (P j ∩ I).filter fun x ↦ x ∉ D ∧ 34*(r:ℤ)^2 ≤ 100*u P x j
  let Q (j : ι) := (P j ∩ I) \ A j
  have hA (j : ι) : A j ⊆ P j ∩ I := filter_subset _ _
  have he : incidences P I J = (∑ j ∈ J, #(A j)) + incidences Q I J := by
    unfold incidences
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hs : Q j ∩ I = Q j := inter_eq_left.mpr (sdiff_subset.trans inter_subset_right)
    rw [hs,add_comm]
    exact (card_sdiff_add_card_eq_card (hA j)).symm
  have hf (x : ι) : cols Q x ∩ J ⊆ cols P x := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp
      (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hj).1).2).1).1⟩
  have hg (x : ι) (hx : x ∈ I) :
      100*#(cols Q x ∩ J) ≤ 69*r + if x ∈ D then 31*r else 0 := by
    split
    · have := (card_le_card (hf x)).trans (h.row x)
      omega
    next hd =>
      rw [add_zero]
      refine h.low_mass x inter_subset_right (hf x) ?_
      intro j hj
      obtain ⟨hj',hna⟩ := mem_sdiff.mp (mem_filter.mp (mem_inter.mp hj).1).2
      exact lt_of_not_ge (fun hu ↦ hna (mem_filter.mpr ⟨hj',hd,hu⟩))
  have hd : 100*incidences Q I J ≤ #I*(69*r) + #D*(31*r) := by
    rw [by_rows,mul_sum]
    refine (sum_le_sum (s := I) hg).trans ?_
    rw [sum_add_distrib,← sum_filter]
    have hu : I.filter (fun x ↦ x ∈ D) = D := by ext; simp [D,bad]
    simp [hu]
  have hi : ∃ j ∈ J, r ≤ 5*#(A j) := by
    by_contra! hn
    have hl : 5*(∑ j ∈ J, #(A j)) ≤ #J*r := by
      rw [mul_sum]
      simpa using sum_le_sum (s := J) fun j hj ↦ (hn j hj).le
    have hr := h.large
    have hb : 8 * #D ≤ 3*r := h.badIn
    nlinarith only [hl,Nat.mul_le_mul_right r h.ihi,Nat.mul_le_mul_right r h.jhi,
      Nat.mul_le_mul_right r hb,hd,he,h.mass,Nat.mul_le_mul hr hr]
  obtain ⟨j,hj,ha⟩ := hi
  exact ⟨j,hj,A j,hA j,ha,fun x hx ↦ Nat.le_of_not_gt (fun hgt ↦
    (mem_filter.mp hx).2.1 (mem_filter.mpr ⟨(mem_inter.mp (hA j hx)).2,hgt⟩)),
    fun x hx ↦ (mem_filter.mp hx).2.2⟩

lemma Bounded.cross (h : Bounded P r) (x l : ι) (I J : Finset ι) :
    u P x l ≤ ((#(P l ∩ I) : ℤ)+#(cols P x ∩ Jᶜ))*r + incidences P Iᶜ J := by
  have he : P l ⊆ (P l ∩ I) ∪ Iᶜ := by
    intro y hy
    by_cases hi : y ∈ I
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,hi⟩)
    exact mem_union_right _ (mem_compl.mpr hi)
  have hu : u P x l ≤ (∑ y ∈ P l ∩ I, N P x y) + ∑ y ∈ Iᶜ, N P x y := by
    have hd : Disjoint (P l ∩ I) Iᶜ :=
      disjoint_left.mpr fun _ ha hb ↦ mem_compl.mp hb (mem_inter.mp ha).2
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg he fun _ _ _ ↦ N_nonneg _ _ _
  rw [sum_N P x Iᶜ] at hu
  have eq : (∑ j ∈ cols P x, (#(Iᶜ ∩ P j) : ℤ)) =
      (∑ j ∈ cols P x ∩ Jᶜ, (#(Iᶜ ∩ P j) : ℤ)) +
      ∑ j ∈ cols P x ∩ J, (#(Iᶜ ∩ P j) : ℤ) := by
    rw [on_compl,← sum_sdiff (show cols P x ∩ J ⊆ cols P x from inter_subset_left)
      (f := fun j ↦ (#(Iᶜ ∩ P j) : ℤ))]
    simp
  rw [eq] at hu
  have hl : (∑ j ∈ cols P x ∩ Jᶜ, (#(Iᶜ ∩ P j) : ℤ)) ≤ (#(cols P x ∩ Jᶜ):ℤ)*r := by
    have hb (j : ι) : (#(Iᶜ ∩ P j) : ℤ) ≤ r := by
      exact_mod_cast (card_le_card (show Iᶜ ∩ P j ⊆ P j from inter_subset_right)).trans (h.col j)
    simpa using sum_le_sum (s := cols P x ∩ Jᶜ) (fun j _ ↦ hb j)
  have hr : (∑ j ∈ cols P x ∩ J, (#(Iᶜ ∩ P j) : ℤ)) ≤ incidences P Iᶜ J := by
    have h' := sum_le_sum_of_subset (f := fun j ↦ #(P j ∩ Iᶜ))
      (show cols P x ∩ J ⊆ J from inter_subset_right)
    simp_rw [inter_comm Iᶜ]
    unfold incidences
    exact_mod_cast h'
  rw [add_mul,add_assoc]
  exact hu.trans (add_le_add (h.sum_N_le x _) (add_le_add hl hr))


lemma Split.choose (h : Split P r I J) :
    ∃ (j l : ι) (A E : Finset ι), Choice P r j l A E := by
  obtain ⟨j,hj,S,hs,hsz,hx,hsu⟩ := h.inner
  obtain ⟨l,hl,hlz⟩ := h.outer
  let E := ((P l ∩ I) ∪ (P j \ I)) ∪ bad P Iᶜ J 10 r
  have he : 200 * #E ≤ 23*r := by
    have hb : #E ≤ #(P l ∩ I) + #(P j \ I) + #(bad P Iᶜ J 10 r) :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have := h.leak j hj
    have := h.badOut
    omega
  have ha : 13*r/100 ≤ #(S \ P l) := by
    have hc := card_inter_add_card_sdiff S (P l)
    have hd : S ∩ P l ⊆ P l ∩ I := by
      intro x hx'
      exact mem_inter.mpr ⟨(mem_inter.mp hx').2,(mem_inter.mp (hs (mem_inter.mp hx').1)).2⟩
    have := card_le_card hd
    omega
  obtain ⟨A,hh,ha⟩ := exists_subset_card_eq ha
  have hy {y : ι} (hmem : y ∈ P l \ E) :
      y ∉ I ∧ y ∉ P j ∧ 10*#(cols P y ∩ J) ≤ r := by
    obtain ⟨hyl,hne⟩ := mem_sdiff.mp hmem
    have ho : y ∉ I :=
      fun hi ↦ hne (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hyl,hi⟩)))
    exact ⟨ho,fun hp ↦ hne (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hp,ho⟩))),
      Nat.le_of_not_gt fun hb ↦ hne (mem_union_right _
        (mem_filter.mpr ⟨mem_compl.mpr ho,hb⟩))⟩
  have hr := h.large
  refine ⟨j,l,A,E,fun hv ↦ mem_compl.mp hl (hv ▸ hj),by omega,by omega,?_,?_,?_,?_,?_⟩
  · intro x hxa
    obtain ⟨hxs,hxl⟩ := mem_sdiff.mp (hh hxa)
    exact mem_sdiff.mpr ⟨(mem_inter.mp (hs hxs)).1,hxl⟩
  · exact fun y hym ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hym).1,(hy hym).2.1⟩
  · exact fun x hxa ↦ hsu x (mem_sdiff.mp (hh hxa)).1
  · intro x hxa
    have hb := hx x (mem_sdiff.mp (hh hxa)).1
    have ht := h.toBounded.cross x l I J
    have hu : 100*(incidences P Iᶜ J : ℤ) ≤ r*(r:ℤ) := by exact_mod_cast h.into
    have h₁ : 100*(#(P l ∩ I) : ℤ)*r ≤ r*(r:ℤ) := by exact_mod_cast Nat.mul_le_mul_right r hlz
    have h₂ : 25*(#(cols P x ∩ Jᶜ) : ℤ)*r ≤ r*(r:ℤ) := by exact_mod_cast Nat.mul_le_mul_right r hb
    nlinarith only [ht,hu,h₁,h₂]
  intro y hym
  have hb := (hy hym).2.2
  have ht := h.toBounded.cross y j Iᶜ Jᶜ
  rw [compl_compl,compl_compl,on_compl] at ht
  have hu : 200*(incidences P I Jᶜ : ℤ) ≤ 3*(r:ℤ)*r := by exact_mod_cast h.away
  have h₁ : 200*(#(P j \ I) : ℤ)*r ≤ r*(r:ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right r (h.leak j hj)
  have h₂ : 10*(#(cols P y ∩ J) : ℤ)*r ≤ r*(r:ℤ) := by exact_mod_cast Nat.mul_le_mul_right r hb
  nlinarith only [ht,hu,h₁,h₂]

end Rota.Energy
