import Arithmetic.Bases.RepeatedPoints.RotaFullFrameMove

/-!
# Freezing the passive and buffer rows

First tag the prescribed occurrences, then balance all rows simultaneously.
After imposing the prescribed placement, take a repair with a minimum sum
of column deficits. Every remaining collision could be removed by a single
transposition, contradicting minimality.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full
namespace Freeze.Board
open Balance

variable {β ι : Type*} [Fintype β] [Fintype ι] {D : Board β ι}
  {g : ι → β → Fin D.b} {X : D.Layout} {u : Fin D.b → ℕ}
  {c d e : Fin D.b} {i : ι}

def bump {b : ℕ} (u : Fin b → ℕ) (d e : Fin b) : ℕ :=
  if e = d then u e + 1 else u e

lemma deficit_rest (X : D.Layout) (i : ι) (hc : e ≠ c) (hd : e ≠ d) :
    D.deficit (move X i c d) e = D.deficit X e := by
  simp only [deficit,strip,move_rest (X := X) i hc hd]

lemma hits_rest (X : D.Layout) (i k : ι) (hc : e ≠ c) (hd : e ≠ d) :
    D.hits (move X i c d) k e = D.hits X k e := by
  simp only [hits,strip,move_rest (X := X) i hc hd]

lemma sum_two {α : Type*} [Fintype α] {c d : α} (hcd : c ≠ d) {f g : α → ℕ}
    (he : ∀ e, e ≠ c → e ≠ d → f e = g e) {l : ℕ}
    (h : f c + f d + l ≤ g c + g d) :
    (∑ e, f e) + l ≤ ∑ e, g e := by
  have hh : ∑ e ∈ (Finset.univ.erase c).erase d, f e =
      ∑ e ∈ (Finset.univ.erase c).erase d, g e := by
    refine Finset.sum_congr rfl fun e hm ↦ ?_
    rw [Finset.mem_erase,Finset.mem_erase] at hm
    exact he e hm.2.1 hm.1
  rw [split_two f hcd,split_two g hcd,hh]
  omega

lemma Change.repair (a : D.Change X u i c d) (h : D.Repair g X u) :
    D.Repair g (move X i c d) (bump u d) := by
  have h₁ := a.main
  have h₂ := a.auxiliary
  refine ⟨a.writes h.toWrites,a.clean h,?_,?_,?_⟩
  · intro e
    by_cases he : e = d
    · rw [bump,if_pos he,he]; exact a.room
    rw [bump,if_neg he]
    exact h.cap e
  · refine le_trans ?_ h.total
    rw [← Nat.add_zero (∑ e, (D.deficit (move X i c d) e + bump u d e))]
    apply sum_two a.ne
    · intro e hc hd
      rw [deficit_rest _ _ hc hd,bump,if_neg hd]
    rw [bump,if_neg a.ne,bump,if_pos rfl]
    omega
  intro k e
  have hh := h.load k e
  have hm := hits X i k c d e
  by_cases hc : e = c
  · subst e
    rw [bump,if_neg a.ne]
    omega
  by_cases hd : e = d
  · subst e
    rw [bump,if_pos rfl]
    omega
  rw [hits_rest _ _ _ hc hd,deficit_rest _ _ hc hd,bump,if_neg hd]
  exact hh

lemma Change.improves (a : D.Change X u i c d) :
    (∑ e, D.deficit (move X i c d) e) < ∑ e, D.deficit X e := by
  rw [Nat.lt_iff_add_one_le]
  apply sum_two a.ne (fun e hc hd ↦ deficit_rest _ _ hc hd)
  have := a.main
  have := a.auxiliary
  omega

lemma Plan.repaired (hg : D.Plan g) :
    ∃ X u, D.Repair g X u ∧ ∀ c, Injective (col X c) := by
  have hh : ∃ m, ∃ X u, D.Repair g X u ∧ (∑ c, D.deficit X c) = m := by
    obtain ⟨X,u,h⟩ := hg.initial
    exact ⟨_,X,u,h,rfl⟩
  obtain ⟨X,u,h,he⟩ := Nat.find_spec hh
  refine ⟨X,u,h,?_⟩
  intro c
  by_contra hc
  obtain ⟨i,d,a⟩ := h.change hc
  exact Nat.find_min hh (a.improves.trans_eq he) ⟨_,_,a.repair h,rfl⟩

theorem finish (D : Board β ι) : ∃ X, Fixed D.M D.T D.b D.A D.F X := by
  obtain ⟨g,hg⟩ := D.plan
  obtain ⟨X,u,h,hc⟩ := hg.repaired
  refine ⟨X,h.rows,fun c ↦ (hc c).injOn,hg.spans h.toWrites,?_⟩
  intro i hi c
  have hh : (D.T i ∩ (fun k ↦ X k c) '' D.Aᶜ).ncard ≤ D.hits X i c := by
    rw [hits,active_eq hi]
    exact ncard_le_ncard (inter_subset_inter Subset.rfl (image_subset_range _ _))
  have he : D.t i = D.b := by rw [t,active_eq hi,D.ok.sizes]
  have h₁ := h.load i c
  have h₂ := h.cap c
  rw [he] at h₁
  have ht : D.hits X i c ≤ 2*(D.b/1000) + 7*D.h := by omega
  exact le_trans (Nat.mul_le_mul_left 200 (hh.trans ht)) D.scale.scarce

end Freeze.Board

/-- A fixed layout suitable for the high-girth routing theorem. -/
theorem frame (β ι : Type*) [Fintype β] [Fintype ι] : FrameAssertion β ι := by
  intro M T n b v A J F W P h
  exact Freeze.Board.finish ⟨M,T,n,b,v,A,J,F,W,P,h⟩

end Rota.Full
