import Arithmetic.Bases.Types.RotaRepeatDouble

/-!
# Three types with an even number of slots

This is the even-width pairing argument of Y.-C. Lin, with a common
scale on the number of entries per slot. All three input bases can
intersect. A doubly counted point would contradict the final rank.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

/-- Width is explicit, so the premises need no transports when reordered. -/
def Three (R : Rank α) (m s : ℕ) (A B C : Finset α) (a b c : ℕ) : Prop :=
  ∃ X Y Z : Fin m → Finset α, Profile A X a (s*a) ∧ Profile B Y b (s*b) ∧
    Profile C Z c (s*c) ∧ ∀ i, R (X i ∪ Y i ∪ Z i) = s*m

lemma three_of (hi : Fintype.card ι = m)
    {X Y Z : ι → Finset α}
    (hx : Profile A X a (s*a)) (hy : Profile B Y b (s*b)) (hz : Profile C Z c (s*c))
    (hr : ∀ i, R (X i ∪ Y i ∪ Z i) = s*m) : Three R m s A B C a b c := by
  let e : Fin m ≃ ι := Fintype.equivOfCardEq (by simp [hi])
  exact ⟨_,_,_,hx.reindex e,hy.reindex e,hz.reindex e,fun _ ↦ hr _⟩

lemma Three.swap (h : Three R m s A B C a b c) : Three R m s B A C b a c := by
  obtain ⟨X,Y,Z,hx,hy,hz,hr⟩ := h
  exact ⟨Y,X,Z,hy,hx,hz,fun i ↦ by rw [union_comm (Y i),hr]⟩

lemma Three.last (h : Three R m s A B C a b c) : Three R m s A C B a c b := by
  obtain ⟨X,Y,Z,hx,hy,hz,hr⟩ := h
  exact ⟨X,Z,Y,hx,hz,hy,fun i ↦ by rw [union_right_comm,hr]⟩

lemma three_pair (hm : 0 < m) (hs : a+b+c = 2*m) (hac : a ≤ c) (hc : c ≤ m)
    (hr : Bound R (s*(2*m))) (hA : Basis R (s*(2*m)) A)
    (hB : Basis R (s*(2*m)) B) (hC : Basis R (s*(2*m)) C) :
    Three R (2*m) s A B C a b c := by
  letI : NeZero m := ⟨hm.ne'⟩
  let g := 2*s
  have hnm : g*Fintype.card (Fin m) = s*(2*m) := by simp [g]; ring
  have he : g*(m-a) + g*a = s*(2*m) := by
    rw [← mul_add,Nat.sub_add_cancel (show a ≤ m by omega)]
    simp_all only [Fintype.card_fin]
  obtain ⟨Y,hy⟩ := regular_profile (Fin m) (s := g) (u := m-a)
    (hB.size.trans hnm.symm) (by simp)
  obtain ⟨I,hi,his⟩ := hy.extract (show m-c ≤ m-a by omega)
  obtain ⟨X,hx,hfull⟩ := complete (t := a) (l := g*a) hr hA (hy.covers hr hB)
    (by simp;omega) (by simp [g]; ring) (by omega)
    (fun i ↦ by rw [hy.size]; omega)
  have hx' : Profile A X a (2*(s*a)) := by rw [← mul_assoc]; exact hx
  obtain ⟨U,hu,hu'⟩ := hx'.halve
  have hab : m-a + (m-c) = b := by omega
  obtain ⟨V,hv,hv',hv''⟩ := hy.double hi his hab
    (show g*(m-c) + g*(m-a) = 2*(s*b) by rw [add_comm,← mul_add,hab]; unfold g; ring)
  let J (p : Fin m × Bool) := U p ∪ V p
  have hpair : Covers R (s*(2*m)) J (Fintype.card (Fin m) + (m-c)) := by
    refine pair_cover hr (hi.covers hr hB) J
      (fun i j ↦ (hv'' i j).trans subset_union_right) ?_
    intro i
    unfold J
    rw [union_union_union_comm,hu',hv',union_comm,hfull]
  have hz : s*a + s*b + s*c = s*(2*m) := by rw [← mul_add,← mul_add,hs]
  obtain ⟨Z,hz',hr'⟩ := complete (t := c) (l := s*c) hr hC hpair
    (by simp; omega) (by simp; ring) (by omega) (fun i ↦ (card_union_le _ _).trans (by
      rw [hu.size,hv.size]; omega))
  exact three_of (by simp;omega) hu hv hz' hr'

/-- Three arbitrary multiplicities and any common scale, with even width. -/
theorem three_even (hm : 0 < m) (hs : a+b+c = 2*m)
    (hr : Bound R (s*(2*m))) (hA : Basis R (s*(2*m)) A)
    (hB : Basis R (s*(2*m)) B) (hC : Basis R (s*(2*m)) C) :
    Three R (2*m) s A B C a b c := by
  by_cases h₁ : a ≤ b
  · by_cases h₂ : b ≤ c
    · exact (three_pair hm (by omega) h₁ (by omega) hr hA hC hB).last
    by_cases h₃ : a ≤ c
    · exact three_pair hm hs h₃ (by omega) hr hA hB hC
    exact (three_pair hm (by omega) (show c ≤ a by omega) (by omega) hr hC hB hA).last.swap.last
  by_cases h₂ : a ≤ c
  · exact (three_pair hm (by omega) (show b ≤ a by omega) (by omega) hr hB hC hA).last.swap
  by_cases h₃ : b ≤ c
  · exact (three_pair hm (by omega) h₃ (by omega) hr hB hA hC).swap
  exact (three_pair hm (by omega) (show c ≤ b by omega) (by omega) hr hC hA hB).swap.last

end Rota.Repeat
