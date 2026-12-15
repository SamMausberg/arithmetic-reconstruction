import Arithmetic.Bases.RankFour.JunoEval
import Arithmetic.Bases.RankFour.JunoSelect

/-! Verification of every family of bridge clauses from the rank axioms. -/

noncomputable section
open Set
namespace Rota.Juno.Logic
open Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {N : I → Rank α}
  {g : Grid α} {S : I → Set α} {a b c d : α}

lemma cases3 (i : I) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

omit [Finite α] in
lemma range3 (f : I → α) : range f = {f 0,f 1,f 2} := by
  ext x
  simp only [mem_range,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    rcases cases3 i with rfl|rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

omit [Finite α] in
lemma bij3 {f : I → α} {T : Set α} (h : BijOn f univ T) :
    T = {f 0,f 1,f 2} := by rw [← h.image_eq,image_univ,range3]

lemma turn_bij (k : Nat) : BijOn (fun i : I ↦ f3 (turn k i.val)) univ univ := by
  have hi : Function.Injective (fun i : I ↦ f3 (turn k i.val)) := by
    intro i j h
    have hh := congrArg Fin.val h
    simp only [f3,turn] at hh
    apply Fin.ext
    split_ifs at hh <;> simp only [Nat.mod_mod] at hh <;> omega
  exact ⟨fun _ _ ↦ mem_univ _, hi.injOn, fun i _ ↦ by
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi i
    exact ⟨j,mem_univ _,hj⟩⟩

omit [Finite α] in
lemma no_grid (R : Rank α) (hg : ∀ i, BijOn (g i) univ (S i))
    (hb : ¬ Rainbow3 N S) (u v w : Nat) :
    val R N g (col 0 u v w) → val R N g (col 1 u v w) → val R N g (col 2 u v w) → False := by
  rw [val_col,val_col,val_col]
  intro h₀ h₁ h₂
  let k (i : I) := if i = 0 then u else if i = 1 then v else w
  let f (i : I) := g i ∘ (fun j : I ↦ f3 (turn (k i) j.val))
  apply hb
  refine ⟨f,fun i ↦ (hg i).comp (turn_bij _),?_⟩
  intro j
  rw [range3]
  rcases cases3 j with rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂

lemma projected_pair (hh : 2 ≤ R {a,b,c}) :
    R {a,b} = 2 ∨ R {a,c} = 2 ∨ R {b,c} = 2 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := R.rank_two_iff.mp hh
  have hne := R.ind_pair_ne hxy
  have hyx : R {y,x} = 2 := (pair_comm x y) ▸ hxy
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> tauto

omit [Finite α] in
lemma link_triangle {Q : Rank α} (hq : ∃ u, R = Q.over {u})
    (hp : Q {a,b} = 2) (hc : R {a,c} = 2) :
    R {a,b} = 2 ∨ Q {a,b,c} = 3 := by
  obtain ⟨u,rfl⟩ := hq
  by_cases he : c ∈ Q.cl {a,b}
  · left
    have hm := Q.cl_mono (show ({a,b} : Set α) ⊆ {u} ∪ {a,b} from subset_union_right) he
    change Q (insert c ({u} ∪ {a,b})) = Q ({u} ∪ {a,b}) at hm
    have hh := Q.mono (show ({u} ∪ {a,c} : Set α) ⊆ insert c ({u} ∪ {a,b}) by
      intro x; simp; tauto)
    have h₁ := Q.over_add {u} {a,c}
    have h₂ := Q.over_add {u} {a,b}
    have h₃ := (Q.over {u}).pair a b
    omega
  · right
    rw [show ({a,b,c} : Set α) = {c,a,b} by ext; simp; tauto]
    exact add_third hp he

lemma two_planes (hp : R {a,b} = 2) (hh : R {a,c,d} = 3) :
    R {a,b,c} = 3 ∨ R {a,b,d} = 3 := by
  have aux (x : α) (ho : x ∉ R.cl {a,b}) : R {a,b,x} = 3 := by
    rw [show ({a,b,x} : Set α) = {x,a,b} by ext; simp; tauto]
    exact add_third hp ho
  by_contra! h
  have hc : c ∈ R.cl {a,b} := by_contra fun he ↦ h.1 (aux c he)
  have hd : d ∈ R.cl {a,b} := by_contra fun he ↦ h.2 (aux d he)
  have he := R.mono (show ({a,c,d} : Set α) ⊆ R.cl {a,b} from
    insert_subset_iff.mpr ⟨R.subset_cl _ (by simp),pair_subset_iff.mpr ⟨hc,hd⟩⟩)
  rw [R.cl_rank] at he
  omega

theorem model (hn : ∀ i, N i univ = 3) (hq : ∀ i, ∃ u, R = (N i).over {u})
    (hS : ∀ i, (N i).Base (S i)) (hb : ¬ Rainbow3 N S)
    (hg : ∀ i, BijOn (g i) univ (S i)) : Facts (val R N g) where
  live a b := by
    rw [val_q,val_l]
    exact fun h ↦ (R.pair_live h).1
  apart a b c := by
    simp only [val_q,val_l]
    intro hp hc
    obtain ⟨ha,hb'⟩ := R.pair_live hp
    by_contra! h
    exact (R.pair_cl_iff ha hb').mp hp ((R.cl_congr ha hc h.1).trans (R.cl_congr hb' hc h.2).symm)
  basis i := by
    rw [val_own,← bij3 (hg _),(hS _).1,hn]
  lift i a b := by
    rw [val_q,val_p]
    intro h
    obtain ⟨u,he⟩ := hq (f3 i)
    rw [he] at h
    have h₁ := (N (f3 i)).over_le {u} {lab g a,lab g b}
    have h₂ := (N (f3 i)).pair (lab g a) (lab g b)
    omega
  proj i a b c := by
    simp only [val_h,val_q]
    intro h
    apply projected_pair
    obtain ⟨u,he⟩ := hq (f3 i)
    rw [he]
    let T := ({lab g a,lab g b,lab g c} : Set α)
    have h₁ := (N (f3 i)).over_add {u} T
    have h₂ := (N (f3 i)).mono (show T ⊆ {u} ∪ T from subset_union_right)
    have h₃ := (N (f3 i)).singleton u
    unfold T at h₁ h₂
    omega
  pair i a b c := by
    rw [val_h,val_p]
    exact triple_pair
  link i a b c := by
    simp only [val_p,val_q,val_h]
    exact link_triangle (hq _)
  plane i a b c d := by
    simp only [val_p,val_h]
    exact two_planes
  block u v w := no_grid R hg hb u v w

end Rota.Juno.Logic
