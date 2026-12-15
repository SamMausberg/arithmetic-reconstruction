import Arithmetic.Bases.Arrays.RotaRegularPad

/-!
# Right classes with quotas on groups of classes
Arbitrary multiplicities include the rank-one and rank-two layers
that occur in completing a flag.
-/
noncomputable section
namespace Rota
open Set Regular

theorem equitable {α β γ κ : Type*} [Finite α] [Finite β] [Finite γ] [Finite κ]
    (row : α → β) (block : α → γ) (cls : α → κ) (t : ℕ) (mult : γ → ℕ)
    (hrow : ∀ i, {x | row x = i}.ncard = t)
    (hblock : ∀ g, {x | block x = g}.ncard = t * mult g)
    (hcls : ∀ g k, {x | block x = g ∧ cls x = k}.ncard ≤ t) :
    ∃ col : α → Fin t, (∀ i, Set.BijOn col {x | row x = i} Set.univ) ∧
      (∀ g j, {x | block x = g ∧ col x = j}.ncard = mult g) ∧
      (∀ g k, Set.InjOn col {x | block x = g ∧ cls x = k}) := by
  let b (x : α) := (block x,cls x)
  have hd : ∀ q, degree b q ≤ t := by
    rintro ⟨g,k⟩
    simpa only [degree,b,Prod.mk.injEq] using hcls g k
  obtain ⟨f,hf,hfv⟩ := new_vertices (b:=b) hblock hd
  obtain ⟨c,hL,hR⟩ := edge_color (left_total hrow hfv) (right_total hd)
  let col (x : α) := c (.inl x)
  let aux (x : Pad b t) := c (.inr x)
  have hdum (q : Aux κ mult) : BijOn aux {x | f x = q} univ := by
    refine bij_fin aux ?_ (hfv q)
    intro x hx y hy h
    exact Sum.inr.inj ((hL (.inr q)).injOn (x₁:=.inr x) (x₂:=.inr y)
      (congrArg Sum.inr (show f x = q from hx))
      (congrArg Sum.inr (show f y = q from hy)) h)
  refine ⟨col, ?_, ?_, ?_⟩
  · intro i
    refine bij_fin col ?_ (hrow i)
    intro x hx y hy h
    exact Sum.inl.inj ((hL (.inl i)).injOn (x₁:=.inl x) (x₂:=.inl y)
      (congrArg Sum.inl (show row x = i from hx))
      (congrArg Sum.inl (show row y = i from hy)) h)
  · intro g j
    have hcard : {q : γ × κ | q.1 = g}.ncard = Nat.card κ := by
      have hs : {q : γ × κ | q.1 = g} = range (Prod.mk g : κ → γ × κ) := by
        ext q
        cases q
        simp [eq_comm]
      rw [hs,ncard_range_of_injective (fun _ _ h => (Prod.mk.inj h).2)]
    have htot := count_color hR Prod.fst g j
    rw [sum_card,hcard] at htot
    have haux := count_color hdum Sigma.fst g j
    simp only [hf,sigma_card,Nat.card_fin] at haux
    have hle : mult g ≤ Nat.card κ := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt j.isLt)
      have hb := balance (b:=b) hblock hd g
      rw [Nat.mul_comm (Nat.card κ)] at hb
      omega
    change {x | block x = g ∧ col x = j}.ncard +
      {x : Pad b t | x.fst.1 = g ∧ aux x = j}.ncard = Nat.card κ at htot
    omega
  · intro g k x hx y hy he
    exact Sum.inl.inj ((hR (g,k)).injOn (x₁:=.inl x) (x₂:=.inl y)
      (show b x = (g,k) from Prod.ext hx.1 hx.2) (show b y = (g,k) from Prod.ext hy.1 hy.2) he)

end Rota
