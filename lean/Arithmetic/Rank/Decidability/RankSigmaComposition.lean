import Arithmetic.Rank.Decidability.RankSigmaBox

/-!
Parallel composition followed by a deterministic launch. The outer box
is reset at every tick before the last input has arrived. This also
handles arity zero, when launch is immediate.
-/
namespace RankUniversal.Box
open Rule
noncomputable section
open scoped Classical

variable {α β : Type} [Fintype β] (b : Box β) (c : β → Box α)

abbrev Combined := (Σ i : β, (c i).Reg) ⊕ b.Reg

def sub (i : β) (r : (c i).Reg) : Combined b c := Sum.inl ⟨i,r⟩

def main (r : b.Reg) : Combined b c := Sum.inr r

def pass (i : β) : α ⊕ (c i).Reg → α ⊕ Combined b c :=
  Sum.map id (sub b c i)

def feed : β ⊕ b.Reg → α ⊕ Combined b c :=
  Sum.elim (fun i => Sum.inr (sub b c i (c i).answer)) (fun r => Sum.inr (main b c r))

def readyIndex (i : β) : α ⊕ Combined b c := Sum.inr (sub b c i (c i).done)

def compose : Box α where
  Reg := Combined b c
  change
    | .inl ⟨i,r⟩ => rename (pass b c i) zero ((c i).change r)
    | .inr r => all (readyIndex b c) (rename (feed b c) zero (b.change r)) Finset.univ.toList
  answer := main b c b.answer
  done := main b c b.done

variable (x : α → ℕ)

theorem parallel (j : ℕ) (i : β) :
    (compose b c).trace x j ∘ sub b c i = (c i).trace x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext r
    change val 0 (Sum.elim x ((compose b c).trace x j))
      (rename (pass b c i) zero ((c i).change r)) = _
    have he : (Sum.elim x ((compose b c).trace x j)) ∘ pass b c i =
        Sum.elim x ((c i).trace x j) := by
      funext u
      cases u with
      | inl a => rfl
      | inr v => exact congrFun ih v
    rw [rename_val,he]
    rfl

def signal (j : ℕ) (i : β) := (c i).trace x j (c i).answer
def ready (j : ℕ) := ∀ i, (c i).trace x j (c i).done ≠ 0
def outer (j : ℕ) : b.Reg → ℕ := (compose b c).trace x j ∘ main b c

theorem launch (j : ℕ) : outer b c x (j+1) =
    if ready c x j then b.step (signal c x j) (outer b c x j) else 0 := by
  funext r
  let y := Sum.elim x ((compose b c).trace x j)
  change val 0 y (all (readyIndex b c) (rename (feed b c) zero (b.change r)) Finset.univ.toList) = _
  have h₁ : (∀ i ∈ Finset.univ.toList, y (readyIndex b c i) ≠ 0) ↔ ready c x j := by
    have he (i : β) : y (readyIndex b c i) = (c i).trace x j (c i).done :=
      congrFun (parallel b c x j i) _
    simp [he,ready]
  have h₂ : y ∘ feed b c = Sum.elim (signal c x j) (outer b c x j) := by
    funext u
    cases u with
    | inl i => exact congrFun (parallel b c x j i) _
    | inr v => rfl
  rw [all_val,rename_val,h₂]
  by_cases h : ready c x j
  · rw [if_pos (h₁.mpr h),if_pos h]; rfl
  · rw [if_neg (mt h₁.mp h),if_neg h]; rfl

theorem launch_at (k : ℕ) (y : β → ℕ)
    (h₀ : ∀ j < k, ¬ready c x j)
    (h₁ : ∀ j ≥ k, ready c x j ∧ signal c x j = y) :
    (∀ j ≤ k, outer b c x j = 0) ∧
    (∀ j, outer b c x (k+j) = b.trace y j) := by
  have hz : ∀ j ≤ k, outer b c x j = 0 := by
    rintro (_|j) hj
    · rfl
    · rw [launch,if_neg (h₀ j hj)]
  refine ⟨hz,?_⟩
  intro j
  induction j with
  | zero => exact hz k le_rfl
  | succ j ih =>
    obtain ⟨hr,hy⟩ := h₁ (k+j) (Nat.le_add_right _ _)
    rw [← Nat.add_assoc,launch,if_pos hr,ih,hy]
    rfl

theorem compose_computes {f : (β → ℕ) → ℕ} {g : β → (α → ℕ) → ℕ}
    (hb : b.Computes f) (hc : ∀ i, (c i).Computes (g i)) :
    (compose b c).Computes (fun x => f (fun i => g i x)) := by
  intro x
  choose delay hd using fun i => hc i x
  let k := Finset.univ.sup delay
  let y := fun i => g i x
  have h₀ (j : ℕ) (hj : j < k) : ¬ready c x j := by
    intro h
    have : k ≤ j := by
      apply Finset.sup_le
      intro i _
      by_contra! h'
      exact h i ((hd i).1 j h')
    omega
  have h₁ (j : ℕ) (hj : k ≤ j) : ready c x j ∧ signal c x j = y := by
    have hh (i : β) := (hd i).2 j ((Finset.le_sup (f := delay) (Finset.mem_univ i)).trans hj)
    exact ⟨fun i => (hh i).1,funext fun i => (hh i).2⟩
  obtain ⟨hz,he⟩ := launch_at b c x k y h₀ h₁
  obtain ⟨m,hm,hm'⟩ := hb y
  refine ⟨k+m,?_,?_⟩
  · intro j hj
    change outer b c x j b.done = 0
    rcases Nat.le_total j k with hk|hk
    · rw [hz j hk]; rfl
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [he]
      exact hm i (by omega)
  · intro j hj
    change outer b c x j b.done ≠ 0 ∧ outer b c x j b.answer = f y
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    rw [he]
    exact hm' i (by omega)

theorem Realizes.comp {f : (β → ℕ) → ℕ} {g : β → (α → ℕ) → ℕ}
    (hf : Realizes f) (hg : ∀ i, Realizes (g i)) :
    Realizes (fun x => f (fun i => g i x)) := by
  obtain ⟨b,hb⟩ := hf
  choose c hc using hg
  exact ⟨compose b c,compose_computes b c hb hc⟩

end
end RankUniversal.Box
