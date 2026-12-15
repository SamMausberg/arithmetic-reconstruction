import Arithmetic.Rank.Profiles.RootSheet
import Arithmetic.Rank.Profiles.RootJoin

/-! Copies agreeing approximately with references give an approximate solution. -/
namespace RankGap.Decoder.Layout
open NCPoly Module Transfer
noncomputable section

variable {Γ E σ K V : Type*} [Field K] [AddCommGroup V] [Module K V] {e : ℕ}
  {X Y Z : Γ → End K V}

theorem read_near (h : ∀ g, Near (X g) (Y g) e) (g : Option Γ) :
    Near (readVar X g) (readVar Y g) e := by
  cases g
  · exact (Near.refl _).mono (Nat.zero_le _)
  · exact h _

variable [FiniteDimensional K V]

theorem pair_near (hx : ∀ g, Near (X g) (Z g) e) (hy : ∀ g, Near (Y g) (Z g) e)
    (t : Term Γ) : Near (pair X Y t) (t.value Z) (2*e) := by
  have hp := (read_near hx t.left).mul (read_near hy t.right)
  rw [two_mul, pair, Term.value]
  split
  · exact hp.neg
  · exact hp

theorem expression_near (hx : ∀ g, Near (X g) (Z g) e) (hy : ∀ g, Near (Y g) (Z g) e)
    (l : Equation Γ) : Near (expression X Y l) (eqValue Z l) (l.length*(2*e)) := by
  rw [expression_sum, ← expression_same, expression_sum]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    sum_near Finset.univ (fun i => pair_near hx hy (l.get i))

variable (P : Gates Γ E σ) [Fintype Γ] [Fintype E] [Fintype σ]
  {X Y : Label Γ E σ → Γ → End K V} (h : (board P).Approx X Y e)

def master (X : Label Γ E σ → Γ → End K V) (g : Γ) := X (.inl g) g

omit [FiniteDimensional K V] in
include h in
theorem col_match (v : Label Γ E σ) (g : Γ) : Near (Y v g) (master X g) (2*e) := by
  have ht : tested (Sum.inl g) v := fun _ he => nomatch he
  have ha := h _ _ ht
  rw [dot P _ _ _ _ ht, sheet, expression_copy] at ha
  have hb : Near (master X g) (Y v g) e := ha
  exact hb.symm.mono (by omega)

include h in
theorem row_match (u : E ⊕ σ) (g : Γ) : Near (X (.inr u) g) (master X g) (2*e) := by
  have ht : tested (.inr u) (.inl g) := fun _ _ he => nomatch he
  have ht' : tested (.inl g) (.inl g) (Γ:=Γ) (E:=E) (σ:=σ) := fun _ he => nomatch he
  have ha := h _ _ ht
  have hb := h _ _ ht'
  rw [dot P _ _ _ _ ht, sheet, expression_copy] at ha
  rw [dot P _ _ _ _ ht', sheet, expression_copy] at hb
  have hx : Near (X (.inr u) g) (Y (.inl g) g) e := ha
  have hy : Near (master X g) (Y (.inl g) g) e := hb
  rw [two_mul]
  exact hx.trans hy.symm

def gateCost (P : Gates Γ E σ) [Fintype E] :=
  1 + 4 * (∑ a, (P.equation a).length)

include h in
theorem recovered : P.Approx (master X) (gateCost P*e) := by
  intro a
  let i : Label Γ E σ := .inr (.inl a)
  have ht : tested i i := by intro j hj; simp [i,showAt] at hj
  have he := h i i ht
  rw [dot P _ _ _ _ ht] at he
  have hf : rk (expression (X i) (Y i) (P.equation a)) ≤ e := he
  have hn := (expression_near (row_match P h (.inl a))
    (col_match P h i) (P.equation a)).symm.rank
  apply hn.trans
  have hs := Finset.single_le_sum (f := fun a => (P.equation a).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  calc
    _ ≤ e + (∑ j, (P.equation j).length) * (2*(2*e)) :=
      Nat.add_le_add hf (Nat.mul_le_mul_right _ hs)
    _ = _ := by unfold gateCost; ring

end
end RankGap.Decoder.Layout
