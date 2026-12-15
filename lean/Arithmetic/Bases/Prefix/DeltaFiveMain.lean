import Arithmetic.Bases.Prefix.DeltaFiveSwap

/-!
# The rank-five conclusion from the three-lift and splitting lemmas

If an initial plan cannot be completed, two of its residual rows are
flexible. Each flexible row must lie on both of its outer lines. The
lines must therefore coincide. Applying this twice collapses an outer
basis.
-/
noncomputable section
open Set Function
namespace Rota.Delta
open Rota.Juno
namespace Five

variable {α : Type*} [Finite α] {M : Rank α} {E D U : Set α}
  {B : I → Set α} {p q u : I → α} {i j k : I}

lemma Plan.lines (h : Plan M B D U p q u) (bridge : BridgeStatement α)
    (he : Blocks M E D U) (hb : Bases M B) (hr : Simple (M.over U) B)
    (hs : Simple (M.over D) B) (hbad : ¬ Solved M E B)
    {a : I → I} (hopt : ∀ j, (lifts M U u (a j)).Base (rest B p q j))
    (hi : Flexible a i) :
    (M.over D).cl (wing p i) = (M.over D).cl (wing q i) := by
  have hopt' : ∀ j, (lifts M U u (a j)).Base (rest B q p j) := by
    intro j
    rw [rest,pair_comm]
    exact hopt j
  have h₁ := h.blocked bridge he hb hr hbad hopt hi
  have h₂ : rest B p q i ⊆ (M.over D).cl (wing q i) := by
    rw [rest,pair_comm]
    exact h.swap.blocked bridge he hb hr hbad hopt' hi
  have h₃ := hs.rank (i := i) (show rest B p q i ⊆ B i from diff_subset)
    (by rw [h.labels.rest_size hb he.five]; decide)
  have h₄ := (M.over D).mono h₁
  have hp := (wing_rank h.left i).1
  have hq := (wing_rank h.right i).1
  rw [(M.over D).cl_rank,hp] at h₄
  exact ((M.over D).cl_eq_of_sub h₁ (by omega)).symm.trans
    ((M.over D).cl_eq_of_sub h₂ (by omega))

lemma collapse_lines (hp : M (range p) = 3) (hk : M {p k,q k} = 2)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : M.cl (wing p i) = M.cl (wing q i))
    (hj : M.cl (wing p j) = M.cl (wing q j)) : False := by
  have eq (t : I) (ht : t ≠ k) (he : M.cl (wing p t) = M.cl (wing q t)) :
      M.cl {p k,q k} = M.cl (wing p t) := by
    apply M.cl_eq_of_sub _ (hk.trans (wing_rank hp t).1.symm)
    apply pair_subset_iff.mpr
    exact ⟨M.subset_cl _ (wing_mem p ht.symm),he.symm.subset (M.subset_cl _ (wing_mem q ht.symm))⟩
  have hh := (eq i hik hi).symm.trans (eq j hjk hj)
  exact (wing_rank hp j).2 (hh.subset (M.subset_cl _ (wing_mem p hij.symm)))

theorem solved (bridge : BridgeStatement α) (complete : CompleteStatement α)
    (he : M.Base E) (h5 : E.ncard = 5) (hb : Bases M B) : Solved M E B := by
  by_contra hbad
  have hgood := good_all bridge complete he h5 hb hbad
  obtain ⟨D,U,p,q,u,he',h⟩ := exists_plan complete he h5 hb
  have hex := exceptional_of_plan bridge he' h hbad
  choose a ha hopt using hex.second
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj⟩ := two_flexible a ha
  have hr := he'.simpleR hgood
  have hs := he'.simpleQ hgood
  obtain ⟨h₁,h₂,h₃⟩ := h.labels k
  exact collapse_lines h.left (hs k _ h₁ _ h₂ h₃) hij hik hjk
    (h.lines bridge he' hb hr hs hbad hopt hi) (h.lines bridge he' hb hr hs hbad hopt hj)

end Five

/-- Rank five with three arbitrary bases and two copies of a common
    basis. The two finite lemmas are kept explicit for separate checking. -/
theorem Rank.rank_five_of {α : Type*} [Finite α] (M : Rank α)
    (bridge : BridgeStatement α) (complete : CompleteStatement α) {E X Y Z : Set α}
    (hn : M univ = 5) (he : M.Base E) (hx : M.Base X) (hy : M.Base Y) (hz : M.Base Z) :
    ∃ a b x y z : Fin 5 → α, range a = E ∧ range b = E ∧ b = a ∘ Five.pattern ∧ range x = X ∧
      range y = Y ∧ range z = Z ∧ ∀ j, M {a j,b j,x j,y j,z j} = 5 := by
  have hb : Five.Bases M ![X,Y,Z] := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  obtain ⟨a,b,f,ha,hb',ho,hf,hc⟩ := Five.solved bridge complete he ((M.base_ncard he).trans hn) hb
  refine ⟨a,b,f 0,f 1,f 2,ha,hb',ho,hf 0,hf 1,hf 2,?_⟩
  intro j
  have hh := hc j
  rw [Five.range3] at hh
  exact hh

end Rota.Delta
