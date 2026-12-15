import Arithmetic.Rank.Machines.RankCellsUpper

/-!
Rationality and algebraicity of the intrinsic cell limits are precisely
third-level predicates. In a single example both are many-one complete
at that level, and all other limits are Liouville numbers.
-/
namespace RankUniversal.Cells
open Tape Graphs Postfix
noncomputable section

theorem limit_unique {g : GraphInput} {x y : ℕ → ℝ}
    (h : Partition g x) (h' : Partition g y) : x = y := by
  funext e
  by_contra he
  obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation he
  have he₁ := h.converges e U (hU.mem_nhds hx)
  have he₂ := h'.converges e V (hV.mem_nhds hy)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (he₁.and he₂)
  obtain ⟨i,hi,hh⟩ := h.infinite e N
  exact Set.disjoint_left.mp hd ((hN i hi).1 hh) ((hN i hi).2 hh)

theorem family {P : ℕ → Prop} (h : SigmaThree P) :
    ∃ g y, Partition g y ∧
      (∀ e, RationalValue (y e) ↔ P e) ∧
      (∀ e, IsAlgebraic ℤ (y e) ↔ P e) ∧
      (∀ e, Liouville (y e) ↔ ¬ P e) ∧
      REPred (fun z : ℕ × ℕ => y z.1 < rat z.2) := by
  obtain ⟨f,hf,he⟩ := row_reduction h
  obtain ⟨g,hg⟩ := realizes hf
  refine ⟨g,limit ∘ f,hg,?_,?_,?_,?_⟩
  · exact fun e => (rational (f e)).trans (he e).symm
  · exact fun e => (algebraic (f e)).trans (he e).symm
  · exact fun e => (liouville (f e)).trans (not_congr (he e).symm)
  · have hu : Computable (fun z : ℕ × ℕ => (f z.1,z.2)) :=
      ((hf.comp Primrec.fst).pair Primrec.snd).to_comp
    have hr := re_precompose uniform_upper hu
    simpa only [Function.comp_apply] using hr

theorem rationality (P : ℕ → Prop) :
    SigmaThree P ↔ ∃ g y, Partition g y ∧ ∀ e, RationalValue (y e) ↔ P e := by
  constructor
  · intro h
    obtain ⟨g,y,hg,hr,_⟩ := family h
    exact ⟨g,y,hg,hr⟩
  · rintro ⟨g,y,hg,hr⟩
    have he : (fun e => RationalValue (y e)) = P := funext (fun e => propext (hr e))
    rw [← he]
    exact hg.upper Horner.rational

theorem algebraicity (P : ℕ → Prop) :
    SigmaThree P ↔ ∃ g y, Partition g y ∧ ∀ e, IsAlgebraic ℤ (y e) ↔ P e := by
  constructor
  · intro h
    obtain ⟨g,y,hg,_,ha,_⟩ := family h
    exact ⟨g,y,hg,ha⟩
  · rintro ⟨g,y,hg,ha⟩
    have he : (fun e => IsAlgebraic ℤ (y e)) = P := funext (fun e => propext (ha e))
    rw [← he]
    exact hg.upper Horner.algebraic

theorem single_graph :
    ∃ g y, Partition g y ∧ CompleteThree (fun e => RationalValue (y e)) ∧
      CompleteThree (fun e => IsAlgebraic ℤ (y e)) ∧
      (∀ e, Liouville (y e) ↔ ¬ RationalValue (y e)) := by
  obtain ⟨g,y,hg,hr,ha,hl,_⟩ := family row_sigma
  have h₁ : (fun e => RationalValue (y e)) = totalRow := funext (fun e => propext (hr e))
  have h₂ : (fun e => IsAlgebraic ℤ (y e)) = totalRow := funext (fun e => propext (ha e))
  exact ⟨g,y,hg,by rw [h₁]; exact row_complete,by rw [h₂]; exact row_complete,
    fun e => (hl e).trans (not_congr (hr e).symm)⟩

end
end RankUniversal.Cells
