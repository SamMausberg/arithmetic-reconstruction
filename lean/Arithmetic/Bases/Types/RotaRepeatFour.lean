import Arithmetic.Bases.Types.RotaRepeatThree

/-! The two-level pairing argument, and the case of a large final type. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

def Four (R : Rank α) (n : ℕ) (A B C D : Finset α) (a b c d : ℕ) : Prop :=
  ∃ X Y Z W : Fin n → Finset α, Profile A X a a ∧ Profile B Y b b ∧
    Profile C Z c c ∧ Profile D W d d ∧ ∀ i, R (X i ∪ Y i ∪ Z i ∪ W i) = n

lemma four_of (hi : Fintype.card ι = n)
    {X Y Z W : ι → Finset α}
    (hx : Profile A X a a) (hy : Profile B Y b b)
    (hz : Profile C Z c c) (hw : Profile D W d d)
    (hr : ∀ i, R (X i ∪ Y i ∪ Z i ∪ W i) = n) : Four R n A B C D a b c d := by
  let e : Fin n ≃ ι := Fintype.equivOfCardEq (by simp [hi])
  exact ⟨_,_,_,_,hx.reindex e,hy.reindex e,hz.reindex e,hw.reindex e,fun _ ↦ hr _⟩

lemma Four.ab (h : Four R n A B C D a b c d) : Four R n B A C D b a c d := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,hr⟩ := h
  exact ⟨Y,X,Z,W,hy,hx,hz,hw,fun i ↦ by rw [union_comm (Y i),hr]⟩

lemma Four.bc (h : Four R n A B C D a b c d) : Four R n A C B D a c b d := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,hr⟩ := h
  exact ⟨X,Z,Y,W,hx,hz,hy,hw,fun i ↦ by rw [union_right_comm _ (Z i) (Y i),hr]⟩

lemma Four.cd (h : Four R n A B C D a b c d) : Four R n A B D C a b d c := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,hr⟩ := h
  exact ⟨X,Y,W,Z,hx,hy,hw,hz,fun i ↦ by rw [union_right_comm,hr]⟩

lemma finish_four [Nonempty ι] (hi : Fintype.card ι = n) (hs : a+b+c+d=n)
    (hr : Bound R n) (hD : Basis R n D)
    {X Y Z : ι → Finset α}
    (hx : Profile A X a a) (hy : Profile B Y b b) (hz : Profile C Z c c)
    (h : Covers R n (fun i ↦ X i ∪ Y i ∪ Z i) (a+b+c)) :
    Four R n A B C D a b c d := by
  have hg (i : ι) : (X i ∪ Y i ∪ Z i).card ≤ n-d := by
    have h₁ := card_union_le (X i ∪ Y i) (Z i)
    have h₂ := card_union_le (X i) (Y i)
    rw [hz.size] at h₁
    rw [hx.size,hy.size] at h₂
    omega
  obtain ⟨W,hw,hfull⟩ := complete (t := d) (l := d) hr hD h
    (by omega) (by rw [hi]) (by omega) hg
  exact four_of hi hx hy hz hw hfull

/-- A paired family of three-type bases, with a simultaneously covered
family of intersections, certifies all possible choices of the fourth type. -/
lemma four_pairs [Nonempty ι] (hi : Fintype.card ι = m) (hs : a+b+c+d=2*m)
    (hd : d ≤ m) (hr : Bound R (2*m)) (hD : Basis R (2*m) D)
    {X Y Z I J : ι → Finset α} {a' b' : ℕ}
    (hx : Profile A X u (2*u)) (hy : Profile B Y v (2*v)) (hz : Profile C Z c (2*c))
    (hI : Profile A I a' (2*a')) (hJ : Profile B J b' (2*b'))
    (hsI : ∀ i, I i ⊆ X i) (hsJ : ∀ i, J i ⊆ Y i)
    (ha : u+a'=a) (hb : v+b'=b)
    (hfull : ∀ i, R (X i ∪ Y i ∪ Z i) = 2*m)
    (h : Covers R (2*m) (fun i ↦ I i ∪ J i) (m-d)) :
    Four R (2*m) A B C D a b c d := by
  obtain ⟨U,hU,hU',hU''⟩ := hx.double (b := a) hI hsI ha (by omega)
  obtain ⟨V,hV,hV',hV''⟩ := hy.double (b := b) hJ hsJ hb (by omega)
  obtain ⟨W,hW,hW'⟩ := hz.halve
  have hp : Fintype.card (ι × Bool) = 2*m := by simp [hi]; omega
  refine finish_four hp hs hr hD hU hV hW ?_
  rw [show a+b+c = Fintype.card ι + (m-d) by omega]
  refine pair_cover hr h _ ?_ ?_
  · intro i j
    exact (union_subset_union (hU'' i j) (hV'' i j)).trans subset_union_left
  · intro i
    rw [union_union_union_comm, union_union_union_comm (U _), hU', hV', hW', hfull]

/-- With width twice a solvable three-type instance, all repeated
positions in a pair may be taken from the second type alone. -/
lemma four_large_of_three (hm : 0 < m) (hs : a+b+c+d=2*m) (hd : d ≤ m)
    (ht : 2*(m-d) ≤ b)
    (hr : Bound R (2*m)) (hB : Basis R (2*m) B) (hD : Basis R (2*m) D)
    (h : Three R m 2 A B C a (b-(m-d)) c) :
    Four R (2*m) A B C D a b c d := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨X,Y,Z,hx,hy,hz,hfull⟩ := h
  obtain ⟨J,hJ,hJ'⟩ := hy.extract (show m-d ≤ b-(m-d) by omega)
  have hc : Covers R (2*m) (fun i ↦ ∅ ∪ J i) (m-d) := by
    simp only [empty_union]
    intro F
    have hu : R B = 2*m := hB.rank
    rw [← rank_project hu hr F]
    exact rank_cover _ (fun x hx ↦ (hJ.count x hx).ge)
  exact four_pairs (Fintype.card_fin m) hs hd hr hD hx hy hz
    (empty_profile A (Fin m)) hJ (fun _ ↦ empty_subset _) hJ' (by omega) (by omega) hfull hc

theorem four_large (hm : 0 < m) (hs : a+b+c+d=2*(2*m)) (hd : d ≤ 2*m)
    (ht : a+c ≤ d) (hr : Bound R (2*(2*m))) (hA : Basis R (2*(2*m)) A)
    (hB : Basis R (2*(2*m)) B) (hC : Basis R (2*(2*m)) C) (hD : Basis R (2*(2*m)) D) :
    Four R (2*(2*m)) A B C D a b c d := by
  apply four_large_of_three (by omega) hs hd (by omega) hr hB hD
  exact three_even hm (by omega) hr hA hB hC

end Rota.Repeat
