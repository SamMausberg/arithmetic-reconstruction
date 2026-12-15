import Arithmetic.Rank.Circuits.GateRig

/-!
# Primitive recursive constraints for the 25-label frames

Each frame has a fixed slot set. The loops over slots are finite
concatenations, independent of the graph input.
-/
namespace RankUniversal.Graphs

namespace Lists
variable {α β γ : Type*} {l : List α} {f : β → α}

theorem selectMap (h : Lists l f) (p : α → Bool) (g : α → γ) (x : γ) :
    x ∈ (l.filter p).map g ↔ ∃ i, p (f i) = true ∧ g (f i) = x := by
  simp only [List.mem_map,List.mem_filter,h _]
  constructor
  · rintro ⟨_,⟨⟨i,rfl⟩,hp⟩,rfl⟩
    exact ⟨i,hp,rfl⟩
  · rintro ⟨i,hp,rfl⟩
    exact ⟨_,⟨⟨i,rfl⟩,hp⟩,rfl⟩

theorem selectBind (h : Lists l f) (p : α → Bool) (g : α → List γ) (x : γ) :
    x ∈ (l.filter p).flatMap g ↔ ∃ i, p (f i) = true ∧ x ∈ g (f i) := by
  simp only [List.mem_flatMap,List.mem_filter,h _]
  constructor
  · rintro ⟨_,⟨⟨i,rfl⟩,hp⟩,hx⟩
    exact ⟨i,hp,hx⟩
  · rintro ⟨i,hp,hx⟩
    exact ⟨_,⟨⟨i,rfl⟩,hp⟩,hx⟩

theorem bind_iff (h : Lists l f) (g : α → List γ) (x : γ) :
    x ∈ l.flatMap g ↔ ∃ i, x ∈ g (f i) := by
  simp only [List.mem_flatMap,h _]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hx⟩
    exact ⟨i,hx⟩
  · rintro ⟨i,hx⟩
    exact ⟨_,⟨i,rfl⟩,hx⟩

end Lists

namespace Encoder
open RankGap.Graph922 RankGap.Transfer

def distinct {α : Type*} [DecidableEq α] (p : α × α) : Bool := decide (p.1 ≠ p.2)

def triple (p : ℕ × ℕ × ℕ) : Bool :=
  decide (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)

def anchorPairs (l : List ℕ) : List (ℕ × ℕ) :=
  (((aug l) ×ˢ (aug l)).filter distinct).map fun p => (anchor p.1,anchor p.2)

def framePairs (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  ((enum (Slot × Slot)).filter (fun s => orth s.1 s.2)).map
    fun s => (whereSlot p.1 p.2 s.1,whereSlot p.1 p.2 s.2)

def outerPairs (p : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  (enum Slot).map fun s => (whereSlot p.1 p.2.1 s,anchor (some p.2.2))

def rigPairs (l : List ℕ) : List (ℕ × ℕ) :=
  anchorPairs l ++ (((l ×ˢ l).filter distinct).flatMap framePairs ++
    ((l ×ˢ (l ×ˢ l)).filter triple).flatMap outerPairs)

section
open Primrec

theorem distinct_prim {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (@distinct α _) := (Primrec.eq.comp fst snd).not.decide

theorem triple_prim : Primrec triple :=
  ((Primrec.eq.comp fst (fst.comp snd)).not.and
    ((Primrec.eq.comp fst (snd.comp snd)).not.and
      (Primrec.eq.comp (fst.comp snd) (snd.comp snd)).not)).decide

theorem anchorPairs_prim : Primrec anchorPairs :=
  PR.map (PR.filter (PR.product aug_prim aug_prim) (Primrec₂.mk (distinct_prim.comp snd)))
    (pair (anchor_prim.comp fst) (anchor_prim.comp snd))

theorem framePairs_prim : Primrec framePairs := by
  unfold framePairs
  apply PR.fixedMap
  intro s
  exact pair ((whereSlot_prim s.1).comp fst snd) ((whereSlot_prim s.2).comp fst snd)

theorem outerPairs_prim : Primrec outerPairs := by
  unfold outerPairs
  apply PR.fixedMap
  intro s
  exact pair ((whereSlot_prim s).comp fst (fst.comp snd))
    (anchor_prim.comp (option_some.comp (snd.comp snd)))

theorem rigPairs_prim : Primrec rigPairs :=
  list_append.comp anchorPairs_prim (list_append.comp
    (PR.bind (PR.filter (PR.product .id .id) (Primrec₂.mk (distinct_prim.comp snd)))
      framePairs_prim)
    (PR.bind (PR.filter (PR.product .id (PR.product .id .id)) (Primrec₂.mk (triple_prim.comp snd)))
      outerPairs_prim))

end

variable {I : Type*} {f : I → ℕ} {l : List ℕ} (h : Lists l f) (inj : Function.Injective f)
include h inj

theorem rig_pairs (p : ℕ × ℕ) :
    p ∈ rigPairs l ↔ ∃ x y, RigBan x y ∧ (node f x,node f y) = p := by
  rw [rigPairs,anchorPairs,aug,List.mem_append,List.mem_append,
    (h.option.product h.option).selectMap,(h.product h).selectBind,
    (h.product (h.product h)).selectBind]
  constructor
  · rintro (⟨⟨i,j⟩,hne,rfl⟩|⟨⟨i,j⟩,hne,hp⟩|⟨⟨i,j,k⟩,hne,hp⟩)
    · simp only [distinct,decide_eq_true_eq,ne_eq,(Option.map_injective inj).eq_iff] at hne
      exact ⟨_,_,.anchor i j hne,rfl⟩
    · simp only [distinct,decide_eq_true_eq,ne_eq,inj.eq_iff] at hne
      obtain ⟨⟨a,b⟩,hs,rfl⟩ := List.mem_map.mp hp
      refine ⟨_,_,.inside i j hne a b (List.mem_filter.mp hs).2,?_⟩
      simp only [slot_eq]
    · simp only [triple,decide_eq_true_eq,ne_eq,inj.eq_iff] at hne
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      refine ⟨_,_,.outside i j k hne.1 hne.2.1 hne.2.2 a,?_⟩
      exact Prod.ext (slot_eq f i j a).symm rfl
  · rintro ⟨x,y,hxy,rfl⟩
    cases hxy with
    | anchor i j ne =>
      exact .inl ⟨(i,j),by simp [distinct,(Option.map_injective inj).eq_iff,ne],rfl⟩
    | inside i j ne a b ho =>
      refine .inr (.inl ⟨(i,j),by simp [distinct,inj.eq_iff,ne],?_⟩)
      exact List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨in_enum _,ho⟩,by simp only [slot_eq]⟩
    | outside i j k ij ik jk a =>
      refine .inr (.inr ⟨(i,j,k),by simp [triple,inj.eq_iff,ij,ik,jk],?_⟩)
      exact List.mem_map.mpr ⟨a,in_enum _,Prod.ext (slot_eq f i j a) rfl⟩

theorem rig_ban (x y : RigNode I) :
    (node f x,node f y) ∈ rigPairs l ↔ RigBan x y := by
  rw [rig_pairs h inj]
  simp [(node_inj f inj).eq_iff]

end Encoder
end RankUniversal.Graphs
