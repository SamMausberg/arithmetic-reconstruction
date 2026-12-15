import Arithmetic.Bases.Packing.MatroidPathCount

/-! The finite augmenting-path theorem used in the rainbow width bound. -/

namespace Rota
open Finset
namespace Path

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- Each marked node has a certified path from the root. The column and
row budgets are shared across all paths. -/
structure Search (c b : α → ι) (f : α) (Step : α → α → Prop)
    (R : Finset α) (d : α → ℕ) (P U : ι → Finset ι) : Prop where
  root : f ∈ R
  ledger : Ledger c b f R P U
  reach : ∀ x ∈ R, ∃ σ e, Walk c b f Step R d x σ e ∧ Budget c R P U x e

variable {c b : α → ι} {f : α} {Step : α → α → Prop} {End : α → Prop}
  {R : Finset α} {d : α → ℕ} {P U : ι → Finset ι} {r : ℕ}

omit [Fintype α] [Fintype ι] in
lemma initial (c b : α → ι) (f : α) (Step : α → α → Prop) :
    Search c b f Step {f} (fun _ ↦ 0) (fun _ ↦ ∅) (fun _ ↦ ∅) := by
  refine ⟨mem_singleton_self _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simp
  intro x hx
  obtain rfl := mem_singleton.mp hx
  refine ⟨Equiv.refl _, fun _ ↦ ∅, ?_, ?_⟩
  · constructor <;> simp [Active]
  · constructor <;> simp

omit [Fintype ι] in
lemma Search.grow_with_children (T : Search c b f Step R d P U) {x : α} {j : ι}
    {σ : Equiv.Perm α} {e : ι → Finset ι} (hx : x ∈ R)
    (w : Walk c b f Step R d x σ e) (v : Budget c R P U x e)
    (hfree : Absent c b f (c x) j) (hnew : j ∉ e (c x))
    (hchild : ∃ y ∉ R, y ≠ f ∧ b y = j ∧ Step x y) :
    ∃ R' d' P', R.card < R'.card ∧ R ⊆ R' ∧
      (∀ y, y ≠ f → b y = j → Step x y → y ∈ R') ∧
      Search c b f Step R' d' P' (extend U j (c x)) := by
  classical
  let S := univ.filter fun y ↦ y ∉ R ∧ y ≠ f ∧ b y = j ∧ Step x y
  have hS : S.Nonempty := by
    obtain ⟨y, hy⟩ := hchild
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have hdis : Disjoint R S := disjoint_left.mpr fun _ hz hz' ↦ (mem_filter.mp hz').2.1 hz
  have hcol : ∀ z ∈ S, z ≠ f ∧ b z = j :=
    fun _ hz ↦ ⟨(mem_filter.mp hz).2.2.1, (mem_filter.mp hz).2.2.2.1⟩
  let d' := fun z ↦ if z ∈ R then d z else R.sup d + 1
  have hd : ∀ z ∈ R, d' z = d z := by intro z hz; simp [d', hz]
  have hRS : R ⊆ R ∪ S := subset_union_left
  have hchildren : ∀ y, y ≠ f → b y = j → Step x y → y ∈ R ∪ S := by
    intro y hy hb hs
    by_cases h : y ∈ R
    · exact hRS h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, hy, hb, hs⟩)
  refine ⟨R ∪ S, d', pay c S P e, ?_, hRS, hchildren, hRS T.root,
    T.ledger.advance v hdis hS hcol, ?_⟩
  · rw [card_union_of_disjoint hdis]
    exact Nat.lt_add_of_pos_right (card_pos.mpr hS)
  intro y hy
  rcases mem_union.mp hy with hy' | hy'
  · obtain ⟨τ, a, p, u⟩ := T.reach y hy'
    exact ⟨τ, a, p.lift hRS hd, u.lift S e (c x) j⟩
  obtain ⟨hne, hyf, hb, hs⟩ := (mem_filter.mp hy').2
  have hlt : ∀ z ∈ R, d' z < d' y := by
    intro z hz
    rw [hd z hz, show d' y = R.sup d + 1 by simp [d', hne]]
    exact Nat.lt_succ_of_le (le_sup hz)
  obtain ⟨τ, hp⟩ := w.append hx hy hne hyf hb hs hchildren hfree hnew hRS hd hlt
  exact ⟨τ, _, hp, v.append hx hy' (hfree y hyf hb) j⟩

omit [Fintype ι] in
lemma Search.grow (T : Search c b f Step R d P U) {x : α} {j : ι}
    {σ : Equiv.Perm α} {e : ι → Finset ι} (hx : x ∈ R)
    (w : Walk c b f Step R d x σ e) (v : Budget c R P U x e)
    (hfree : Absent c b f (c x) j) (hnew : j ∉ e (c x))
    (hchild : ∃ y ∉ R, y ≠ f ∧ b y = j ∧ Step x y) :
    ∃ R' d' P' U', R.card < R'.card ∧ Search c b f Step R' d' P' U' := by
  obtain ⟨R',d',P',hlt,_,_,T'⟩ := T.grow_with_children hx w v hfree hnew hchild
  exact ⟨R',d',P',_,hlt,T'⟩

lemma Search.complete {R : Finset α} {d : α → ℕ} {P U : ι → Finset ι} (T : Search c b f Step R d P U)
    (hw : 4 * r ≤ Fintype.card ι + 3)
    (hc : ∀ i, (univ.filter (fun x ↦ c x = i)).card ≤ r)
    (hb : ∀ j, (univ.filter (fun x ↦ b x = j)).card ≤ r)
    (hdup : ∃ y, y ≠ f ∧ b y = b f ∧ c y = c f)
    (hcover : EdgeCover c b f Step End) :
    ∃ (σ : Equiv.Perm α) (d : α → ℕ), Improvement c b f Step End σ d := by
  obtain ⟨i, j, hlt, hfree, hp⟩ := T.ledger.usable T.root hw hc hb
  obtain ⟨x, hx, hcx, hstep⟩ := hcover R i j T.root hlt
  subst i
  obtain ⟨σ, e, w, v⟩ := T.reach x hx
  have hnew : j ∉ e (c x) := fun hj ↦ hp (v.ended hj)
  rcases hstep with ⟨rfl, hend⟩ | hchild
  · exact ⟨σ, d, w.finish hdup hfree hnew hend⟩
  · obtain ⟨R', d', P', U', hlt', T'⟩ := T.grow hx w v hfree hnew hchild
    exact T'.complete hw hc hb hdup hcover
termination_by Fintype.card α - R.card
decreasing_by
  have := R'.card_le_univ
  omega

end Path

/-- Finite path and incidence theorem. A matroid supplies the edge cover
through the span of the marked entries of each shortened column. -/
theorem pathAssertion (α ι : Type*) [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] : PathAssertion α ι := by
  intro r c b f Step End hw hc hb hdup hcover
  exact (Path.initial c b f Step).complete hw hc hb hdup hcover

end Rota
