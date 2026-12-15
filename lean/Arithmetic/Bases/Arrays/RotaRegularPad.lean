import Arithmetic.Bases.Arrays.RotaRegularSplit
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod

/-!
# Completing the right side of a grouped bipartite multigraph
For each right vertex add as many labelled edges as its degree needs.
Within one block their other endpoints can be assigned to new rows.
-/
noncomputable section
namespace Rota.Regular
open Set Classical

variable {E G K A : Type*} [Finite E] [Finite G] [Finite K] [Finite A]

def degree (b : E → G × K) (q : G × K) := {x | b x = q}.ncard

abbrev Pad (b : E → G × K) (t : ℕ) := Σ q, Fin (t - degree b q)
abbrev Aux (K : Type*) (m : G → ℕ) := Σ g, Fin (Nat.card K - m g)

def endpoint (b : E → G × K) (t : ℕ) : E ⊕ Pad b t → G × K :=
  Sum.elim b Sigma.fst

variable {b : E → G × K} {t : ℕ} {m : G → ℕ}

omit [Finite E] [Finite G] [Finite K] in
lemma extra (q : G × K) :
    {x : Pad b t | x.fst = q}.ncard = t - degree b q := by
  rw [sigma_card, Nat.card_fin]

lemma right_total (hd : ∀ q, degree b q ≤ t) (q : G × K) :
    {x | endpoint b t x = q}.ncard = t := by
  rw [sum_card]
  change degree b q + {x : Pad b t | x.fst = q}.ncard = _
  rw [extra,Nat.add_sub_of_le (hd q)]

lemma balance (hb : ∀ g, {x | (b x).1 = g}.ncard = t*m g)
    (hd : ∀ q, degree b q ≤ t) (g : G) :
    {e : Pad b t | e.fst.1 = g}.ncard + t*m g = Nat.card K * t := by
  letI := Fintype.ofFinite K
  have h₁ := count_all {x | (b x).1 = g} (fun x => (b x).2)
  have h₂ := count_all {x : Pad b t | x.fst.1 = g} (fun x => x.fst.2)
  rw [← hb g,h₂,h₁,← Finset.sum_add_distrib]
  have h (k : K) :
      (part {e : Pad b t | e.fst.1 = g} (fun e => e.fst.2) k).ncard +
      (part {e | (b e).1 = g} (fun e => (b e).2) k).ncard = t := by
    have h₃ : part {e : Pad b t | e.fst.1 = g} (fun e => e.fst.2) k =
        {e : Pad b t | e.fst = (g,k)} := by ext e; simp [part,Prod.ext_iff]
    have h₄ : part {e | (b e).1 = g} (fun e => (b e).2) k =
        {e | b e = (g,k)} := by ext e; simp [part,Prod.ext_iff]
    rw [h₃,h₄,extra]
    exact Nat.sub_add_cancel (hd _)
  simp_rw [h]
  simp [Nat.card_eq_fintype_card]

lemma new_vertices (hb : ∀ g, {x | (b x).1 = g}.ncard = t*m g)
    (hd : ∀ q, degree b q ≤ t) :
    ∃ f : Pad b t → Aux K m, (∀ e, (f e).fst = e.fst.1) ∧
      (∀ u, {e | f e = u}.ncard = t) := by
  apply split (fun e : Pad b t => e.fst.1) (fun g => Nat.card K - m g) t
  intro g
  rw [Nat.sub_mul]
  have h := balance hb hd g
  rw [Nat.mul_comm t] at h
  omega

omit [Finite A] in
lemma left_total {l : E → A} (hl : ∀ i, {x | l x = i}.ncard = t)
    {f : Pad b t → Aux K m} (hf : ∀ u, {e | f e = u}.ncard = t)
    (a : A ⊕ Aux K m) :
    {x | Sum.map l f x = a}.ncard = t := by
  rw [sum_card]
  cases a <;> simp [hl,hf]

omit [Finite E] [Finite A] [Finite G] in
lemma count_color {l : E → A} {c : E → Fin t}
    (h : ∀ a, BijOn c {x | l x = a} univ) (u : A → G) (g : G) (j : Fin t) :
    {x | u (l x) = g ∧ c x = j}.ncard = {a | u a = g}.ncard := by
  let s := {x | u (l x) = g ∧ c x = j}
  have he : l '' s = {a | u a = g} := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.1
    · intro ha
      obtain ⟨x,hx,hc⟩ := (h a).surjOn (mem_univ j)
      change l x = a at hx
      exact ⟨x,⟨by rw [hx]; exact ha,hc⟩,hx⟩
  have hi : InjOn l s := by
    intro x hx y hy h'
    exact (h (l y)).injOn (x₁:=x) (x₂:=y) h' rfl (hx.2.trans hy.2.symm)
  rw [← he,ncard_image_of_injOn hi]

end Rota.Regular
