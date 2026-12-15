import Arithmetic.Bases.Prefix.DeltaGraph

/-! Selection of two rank-three columns while preserving two prescribed contractions. -/
noncomputable section
open Set
namespace Rota.Juno

open Rota.Delta

variable {α : Type*} [Finite α] {Q P S : Rank α} {a b u v w x y : α}

def Fill (Q P S : Rank α) (a b : α) : Prop :=
  ∃ x x' y y', P {x,x'} = 2 ∧ S {y,y'} = 2 ∧ Q {a,x,y} = 3 ∧ Q {b,x',y'} = 3

def Links (Q P : Rank α) (a : α) : Prop :=
  P (Q.over {a}).live = 2 ∧ Q.over {a} P.live = 2

def edges (Q P S : Rank α) (a : α) : Set (Set α × Set α) :=
  {e | ∃ x ∈ P.live, ∃ y ∈ S.live,
    Q.over {a} {x,y} = 2 ∧ P.cl {x} = e.1 ∧ S.cl {y} = e.2}

omit [Finite α] in
lemma fill_flip (h : Fill Q P S a b) : Fill Q S P a b := by
  obtain ⟨x,x',y,y',hx,hy,h,h'⟩ := h
  exact ⟨y,y',x,x',hy,hx,by rw [pair_comm]; exact h,by rw [pair_comm]; exact h'⟩

omit [Finite α] in
lemma fill_swap (h : Fill Q P S a b) : Fill Q P S b a := by
  obtain ⟨x,x',y,y',hx,hy,h,h'⟩ := h
  exact ⟨x',x,y',y,by rw [pair_comm]; exact hx,by rw [pair_comm]; exact hy,h',h⟩

omit [Finite α] in
lemma edges_swap {A B : Set α} : (A,B) ∈ edges Q P S a ↔ (B,A) ∈ edges Q S P a := by
  constructor <;> rintro ⟨x,hx,y,hy,hxy,h₁,h₂⟩ <;>
    exact ⟨y,hy,x,hx,(pair_comm x y) ▸ hxy,h₂,h₁⟩

lemma edges_left (h : Links Q S a) (hx : x ∈ P.live) (hx' : x ∈ (Q.over {a}).live) :
    ∃ D, (P.cl {x},D) ∈ edges Q P S a := by
  obtain ⟨y,hy,hxy⟩ := (Q.over {a}).exists_partner hx' h.2.ge
  exact ⟨_, x,hx,y,hy,hxy,rfl,rfl⟩

lemma edges_left_two (hp : Links Q P a) (hs : Links Q S a) :
    ∃ A B C D, (A,C) ∈ edges Q P S a ∧ (B,D) ∈ edges Q P S a ∧ A ≠ B := by
  obtain ⟨x,hx,x',hx',hxx'⟩ := P.rank_two_iff.mp hp.1.ge
  obtain ⟨hl,hl'⟩ := P.pair_live hxx'
  obtain ⟨C,hC⟩ := edges_left hs hl hx
  obtain ⟨D,hD⟩ := edges_left hs hl' hx'
  exact ⟨_,_,_,_,hC,hD,(P.pair_cl_iff hl hl').mp hxx'⟩

lemma rich (hp : Links Q P a) (hs : Links Q S a) :
    Fits (edges Q P S a) (edges Q P S a) := by
  apply fits_self (edges_left_two hp hs)
  obtain ⟨A,B,C,D,hc,hd,hab⟩ := edges_left_two hs hp
  exact ⟨C,D,A,B,edges_swap.mpr hc,edges_swap.mpr hd,hab⟩

omit [Finite α] in
lemma rank_pair_over (ha : a ∈ Q.live) :
    Q.over {a} {x,y} = 2 ↔ Q {a,x,y} = 3 := by
  have h := Q.over_add {a} {x,y}
  rw [singleton_union,show Q {a} = 1 from ha] at h
  omega

lemma fill_of_fits (ha : a ∈ Q.live) (hb : b ∈ Q.live)
    (h : Fits (edges Q P S a) (edges Q P S b)) : Fill Q P S a b := by
  obtain ⟨A,B,C,D,⟨x,hx,y,hy,hxy,hxc,hyc⟩,⟨x',hx',y',hy',hxy',hxc',hyc'⟩,hab,hcd⟩ := h
  have hxx' := (P.pair_cl_iff hx hx').mpr
    (show P.cl {x} ≠ P.cl {x'} by rw [hxc,hxc']; exact hab)
  have hyy' := (S.pair_cl_iff hy hy').mpr
    (show S.cl {y} ≠ S.cl {y'} by rw [hyc,hyc']; exact hcd)
  exact ⟨x,x',y,y',hxx',hyy',(rank_pair_over ha).mp hxy,(rank_pair_over hb).mp hxy'⟩


omit [Finite α] in
lemma live_over (ha : a ∈ Q.live) :
    x ∈ (Q.over {a}).live ↔ Q {a,x} = 2 := by
  have h := Q.over_add {a} {x}
  rw [singleton_union,show Q {a} = 1 from ha] at h
  rw [Rank.mem_live]
  omega

omit [Finite α] in
lemma triple_pair (h : Q {a,b,u} = 3) : Q {a,b} = 2 := by
  have h' := Q.insert_le {a,b} u
  rw [show insert u ({a,b} : Set α) = {a,b,u} by ext; simp; tauto] at h'
  have h'' := Q.pair a b
  omega

lemma active (hab : Q {a,b} = 2) (hx : x ∈ Q.live) :
    x ∈ (Q.over {a}).live ∨ x ∈ (Q.over {b}).live := by
  obtain ⟨ha,hb⟩ := Q.pair_live hab
  rw [live_over ha,live_over hb]
  by_contra! h
  exact (Q.pair_cl_iff ha hb).mp hab
    ((Q.cl_congr ha hx h.1).trans (Q.cl_congr hb hx h.2).symm)

def cls (P : Rank α) (A : Set α) : Set α :=
  {x | x ∈ P.live ∧ P.cl {x} = A}

lemma class_edge {A : Set α} (hsy : y ∈ S.live) (hy : y ∈ (Q.over {a}).live)
    (h : 2 ≤ Q.over {a} (cls P A)) : (A,S.cl {y}) ∈ edges Q P S a := by
  obtain ⟨x,⟨hx,hxc⟩,hxy⟩ := (Q.over {a}).exists_partner hy h
  exact ⟨x,hx,y,hsy,(pair_comm y x) ▸ hxy,hxc,rfl⟩

lemma class_single {A A' C D E : Set α} (hs : Links Q S a) (hA : A ≠ A')
    (hedges : edges Q P S a = {(A,C),(A',D)}) :
    Q.over {a} (cls P E) ≤ 1 := by
  by_contra! h
  obtain ⟨y,hy,z,hz,hyz⟩ := S.rank_two_iff.mp hs.1.ge
  obtain ⟨hsy,hsz⟩ := S.pair_live hyz
  have hne := (S.pair_cl_iff hsy hsz).mp hyz
  have h₁ := class_edge (P := P) hsy hy h
  have h₂ := class_edge (P := P) hsz hz h
  rw [hedges] at h₁ h₂
  simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at h₁ h₂
  grind

lemma class_outside {A : Set α} (ha : a ∈ Q.live) (hc : 2 ≤ Q (cls P A))
    (he : a ∈ Q.cl (cls P A)) (hy : y ∈ S.live) (ho : y ∉ Q.cl (cls P A)) : (A,S.cl {y}) ∈ edges Q P S a := by
  have hc' : 1 ≤ Q.over {a} (cls P A) := by
    have h₁ := Q.mono (show cls P A ⊆ {a} ∪ cls P A from subset_union_right)
    have h₂ := Q.over_add {a} (cls P A)
    rw [show Q {a} = 1 from ha] at h₂
    omega
  obtain ⟨x,hx,hx'⟩ := (Q.over {a}).rank_pos_iff.mp hc'
  have hax := (live_over ha).mp hx'
  have hy' : y ∉ Q.cl {a,x} := by
    intro hm
    have hs : ({a,x} : Set α) ⊆ Q.cl (cls P A) :=
      pair_subset_iff.mpr ⟨he,Q.subset_cl _ hx⟩
    exact ho ((Q.cl_closed _).subset (Q.cl_mono hs hm))
  change ¬ Q {y,a,x} = Q {a,x} at hy'
  rw [show ({y,a,x} : Set α) = {a,x,y} by ext; simp; tauto] at hy'
  have hl := Q.mono (show ({a,x} : Set α) ⊆ {a,x,y} by rw [pair_subset_iff]; simp)
  have hu := Q.insert_le {a,x} y
  rw [show insert y ({a,x} : Set α) = {a,x,y} by ext; simp; tauto] at hu
  exact ⟨x,hx.1,y,hy,(rank_pair_over ha).mpr (by omega),hx.2,rfl⟩

omit [Finite α] in
lemma class_center {C : Set α} (hc : 2 ≤ Q C) (h : Q.over {a} C ≤ 1) :
    Q C = 2 ∧ a ∈ Q.cl C := by
  have h₁ := Q.over_add {a} C
  rw [singleton_union] at h₁
  have h₂ := Q.mono (subset_insert a C)
  have h₃ := Q.singleton a
  change _ ∧ Q (insert a C) = Q C
  omega

lemma class_low {A A' C D E : Set α} (h : Q {a,b,u} = 3)
    (ha : Links Q S a) (hb : Links Q S b) (hu : u ∈ Q.cl S.live)
    (hA : A ≠ A') (hC : C ≠ D)
    (hea : edges Q P S a = {(A,C),(A',D)}) (heb : edges Q P S b = {(A,D),(A',C)}) :
    Q (cls P E) ≤ 1 := by
  by_contra! hc
  obtain ⟨hla,hlb⟩ := Q.pair_live (triple_pair h)
  obtain ⟨hr,he⟩ := class_center hc (class_single ha hA hea)
  obtain ⟨_,he'⟩ := class_center hc (class_single hb hA heb)
  have hno : ¬ S.live ⊆ Q.cl (cls P E) := by
    intro hs
    have hsu : u ∈ Q.cl (cls P E) := (Q.cl_closed _).subset (Q.cl_mono hs hu)
    have hm := Q.mono (show ({a,b,u} : Set α) ⊆ Q.cl (cls P E) from
      insert_subset_iff.mpr ⟨he,pair_subset_iff.mpr ⟨he',hsu⟩⟩)
    rw [Q.cl_rank] at hm
    omega
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hno
  have e₁ := class_outside hla hc he hy hy'
  have e₂ := class_outside hlb hc he' hy hy'
  rw [hea] at e₁
  rw [heb] at e₂
  simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at e₁ e₂
  grind

lemma live_low {A A' C D : Set α} (h : Q {a,b,u} = 3)
    (ha : Links Q S a) (hb : Links Q S b) (hu : u ∈ Q.cl S.live)
    (hA : A ≠ A') (hC : C ≠ D)
    (hea : edges Q P S a = {(A,C),(A',D)}) (heb : edges Q P S b = {(A,D),(A',C)}) :
    Q P.live ≤ 2 := by
  have sub : P.live ∩ Q.live ⊆ cls P A ∪ cls P A' := by
    rintro x ⟨hx,hx'⟩
    rcases active (triple_pair h) hx' with hx''|hx''
    · obtain ⟨T,hT⟩ := edges_left ha hx hx''
      rw [hea] at hT
      simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hT
      exact hT.elim (fun he ↦ Or.inl ⟨hx,he.1⟩) (fun he ↦ Or.inr ⟨hx,he.1⟩)
    · obtain ⟨T,hT⟩ := edges_left hb hx hx''
      rw [heb] at hT
      simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hT
      exact hT.elim (fun he ↦ Or.inl ⟨hx,he.1⟩) (fun he ↦ Or.inr ⟨hx,he.1⟩)
  rw [← Q.live_inter_rank P.live]
  exact (Q.mono sub).trans ((Q.union_le _ _).trans (Nat.add_le_add
    (class_low h ha hb hu hA hC hea heb) (class_low h ha hb hu hA hC hea heb)))

lemma obstruction (h : Q {a,b,u} = 3)
    (pa : Links Q P a) (pb : Links Q P b)
    (sa : Links Q S a) (sb : Links Q S b)
    (hsu : u ∈ Q.cl S.live) (hbad : ¬ Fill Q P S a b) : Q P.live ≤ 2 := by
  obtain ⟨ha,hb⟩ := Q.pair_live (triple_pair h)
  obtain ⟨A,A',C,D,hA,hC,hea,heb⟩ :=
    crossed (rich pa sa) (rich pb sb) (fun hf ↦ hbad (fill_of_fits ha hb hf))
  exact live_low h sa sb hsu hA hC hea heb

end Rota.Juno
