import Arithmetic.Bases.RepeatedPoints.RotaFullFrameSpare

/-! A local swap preserves prescriptions and does not create a protected conflict. -/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze.Board
open Balance

variable {β ι : Type*} [Fintype β] [Fintype ι] {D : Board β ι}
  {g : ι → β → Fin D.b} {X : D.Layout} {u : Fin D.b → ℕ}
  {c d e : Fin D.b} {i k : ι}

def move {b : ℕ} (X : ι → Fin b → β) (i : ι) (c d : Fin b) :=
  switch X c d {i}

lemma move_own (X : D.Layout) (i : ι) (c d e : Fin D.b) :
    move X i c d i e = X i (Equiv.swap c d e) := by
  simp [move,switch]

lemma move_other {X : D.Layout} {i k : ι} (hk : k ≠ i) (c d : Fin D.b) :
    move X i c d k = X k := by
  funext
  simp [move,switch,hk]

lemma move_rest (i : ι) (hc : e ≠ c) (hd : e ≠ d) :
    col (move X i c d) e = col X e :=
  switch_rest hc hd

namespace Change
variable (a : D.Change X u i c d)
include a

lemma ne : c ≠ d := by
  intro he
  exact a.unused ⟨i,by rw [he]; rfl⟩

lemma fresh {e : Fin D.b} (h : move X i c d i e ≠ X i e) :
    move X i c d i e ∉ strip X e := by
  by_cases hc : e = c
  · rw [hc,move_own,Equiv.swap_apply_left]
    exact a.unused
  by_cases hd : e = d
  · rw [hd,move_own,Equiv.swap_apply_right]
    exact a.absent
  exact (h (congrFun (move_rest (X := X) i hc hd) i)).elim

lemma writes (h : D.Writes g X) : D.Writes g (move X i c d) := by
  constructor
  · intro k
    by_cases hk : k = i
    · subst k
      have he : move X i c d i = X i ∘ Equiv.swap c d := funext (move_own X i c d)
      rw [he]
      exact ⟨(h.rows i).1.comp (Equiv.swap c d).injective,
        ((Equiv.swap c d).surjective.range_comp _).trans (h.rows i).2⟩
    rw [move_other hk]
    exact h.rows k
  intro k x hx
  by_cases hk : k = i
  · subst k
    have hc : g i x ≠ c := by
      intro he
      have ht := h.assigned i x hx
      rw [he] at ht
      exact a.free (Or.inl (ht.symm ▸ hx))
    have hd : g i x ≠ d := by
      intro he
      have ht := h.assigned i x hx
      rw [he] at ht
      exact a.spare.2 (ht.symm ▸ hx)
    rw [move_own,Equiv.swap_apply_of_ne_of_ne hc hd,h.assigned i x hx]
  rw [move_other hk,h.assigned k x hx]

lemma clean (h : D.Repair g X u) (e : Fin D.b) :
    InjOn (col (move X i c d) e) (D.protectedRows (move X i c d) e) := by
  let Z := move X i c d
  have he (k l : ι) (hn : k ≠ l) (heq : Z k e = Z l e) : Z k e = X k e := by
    by_cases hk : k = i
    · subst k
      by_contra h'
      exact a.fresh h' ⟨l,((congrFun (move_other (X := X) (Ne.symm hn) c d) e).symm.trans
        heq.symm)⟩
    exact congrFun (move_other hk c d) e
  have hs (k) (hk : k ∈ D.protectedRows Z e) (he : Z k e = X k e) :
      k ∈ D.protectedRows X e := by
    simp only [protectedRows,mem_setOf_eq] at hk ⊢
    rwa [he] at hk
  intro k hk l hl hkl
  change Z k e = Z l e at hkl
  by_contra hne
  have hk' := he k l hne hkl
  have hl' := he l k (Ne.symm hne) hkl.symm
  exact hne (h.clean e (hs k hk hk') (hs l hl hl') (hk'.symm.trans (hkl.trans hl')))

lemma main : D.deficit (move X i c d) c + 1 ≤ D.deficit X c := by
  let Z := move X i c d
  obtain ⟨k,hk,hke⟩ := a.copy
  have hs : insert (X i d) (strip X c) ⊆ strip Z c := by
    rintro x (h|⟨l,rfl⟩)
    · subst x
      exact ⟨i,by simp [col,Z,move_own]⟩
    by_cases hl : l = i
    · subst l
      exact ⟨k,(congrFun (move_other hk c d) c).trans hke⟩
    exact ⟨l,congrFun (move_other hl c d) c⟩
  have he := ncard_le_ncard hs
  rw [ncard_insert_of_notMem a.unused] at he
  have := strip_bound Z c
  change D.n - (strip Z c).ncard + 1 ≤ D.n - (strip X c).ncard
  omega

lemma auxiliary : D.deficit (move X i c d) d ≤ D.deficit X d := by
  have hs : insert (X i c) (strip X d \ {X i d}) ⊆ strip (move X i c d) d := by
    rintro x (h|⟨⟨l,rfl⟩,hn⟩)
    · subst x
      exact ⟨i,by simp [col,move_own]⟩
    have hl : l ≠ i := by rintro rfl; exact hn rfl
    exact ⟨l,congrFun (move_other hl c d) d⟩
  have he := ncard_le_ncard hs
  rw [ncard_insert_of_notMem (show X i c ∉ strip X d \ {X i d} from fun h ↦ a.absent h.1),
    ncard_diff_singleton_add_one (show X i d ∈ strip X d from ⟨i,rfl⟩)] at he
  exact Nat.sub_le_sub_left he _

omit a in
lemma hits (X : D.Layout) (i k : ι) (c d e : Fin D.b) :
    D.hits (move X i c d) k e ≤ D.hits X k e + 1 := by
  have hs : D.L k ∩ strip (move X i c d) e ⊆
      (D.L k ∩ strip X e) ∪ {move X i c d i e} := by
    rintro _ ⟨hx,l,rfl⟩
    by_cases hl : l = i
    · subst l; exact Or.inr rfl
    exact Or.inl ⟨hx,l,(congrFun (move_other hl c d) e).symm⟩
  refine (ncard_le_ncard hs).trans ?_
  exact (ncard_union_le _ _).trans_eq (by rw [ncard_singleton]; rfl)

end Change
end Rota.Full.Freeze.Board
