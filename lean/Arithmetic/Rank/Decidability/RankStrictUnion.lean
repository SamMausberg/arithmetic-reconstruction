import Arithmetic.Rank.Decidability.RankGraphUpper
import Arithmetic.Rank.Circuits.GateRender
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
Fitting ranks under disjoint union. A primitive recursive operation
on sparse graph codes implements the sum, including on graphs with
redundant prohibited pairs.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 Primrec
noncomputable section

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {n a b : ℕ}

theorem disjoint (ha : IsLeast (rankSet K G n) a) (hb : IsLeast (rankSet K H n) b) :
    IsLeast (rankSet K (G ⊕g H) n) (a+b) := by
  let e := Equiv.sumProdDistrib α β (Fin n)
  constructor
  · obtain ⟨A,hA,rfl⟩ := ha.1
    obtain ⟨B,hB,rfl⟩ := hb.1
    let M := Matrix.fromBlocks A 0 0 B
    refine ⟨Matrix.reindex e.symm e.symm M,⟨?_,?_⟩,?_⟩
    · rintro (i|i) r s
      · exact hA.1 i r s
      · exact hB.1 i r s
    · rintro (i|i) (j|j) hne hno r s
      · exact hA.2 i j (fun h => hne (congrArg Sum.inl h)) hno r s
      · rfl
      · rfl
      · exact hB.2 i j (fun h => hne (congrArg Sum.inr h)) hno r s
    · rw [Matrix.rank_reindex]
      exact NCPoly.rank_fromBlocks A B
  · rintro _ ⟨M,hM,rfl⟩
    let f := Prod.map (@Sum.inl α β) (id : Fin n → Fin n)
    let g := Prod.map (@Sum.inr α β) (id : Fin n → Fin n)
    let A := M.submatrix f f
    let B := M.submatrix g g
    have hA : FitsGraph G A :=
      ⟨fun i => hM.1 (.inl i),fun i j hn he =>
        hM.2 (.inl i) (.inl j) (fun h => hn (Sum.inl.inj h)) he⟩
    have hB : FitsGraph H B :=
      ⟨fun i => hM.1 (.inr i),fun i j hn he =>
        hM.2 (.inr i) (.inr j) (fun h => hn (Sum.inr.inj h)) he⟩
    have he : Matrix.reindex e e M = Matrix.fromBlocks A 0 0 B := by
      ext i j
      rcases i with ⟨i,r⟩|⟨i,r⟩ <;> rcases j with ⟨j,s⟩|⟨j,s⟩
      · rfl
      · exact hM.2 (.inl i) (.inr j) (by simp) (by simp) r s
      · exact hM.2 (.inr i) (.inl j) (by simp) (by simp) r s
      · rfl
    rw [←Matrix.rank_reindex e e,he,NCPoly.rank_fromBlocks]
    exact Nat.add_le_add (ha.2 ⟨A,hA,rfl⟩) (hb.2 ⟨B,hB,rfl⟩)

def edge (s : GraphInput) (i j : ℕ) :=
  decide (i ≠ j ∧ (i,j) ∉ s.2 ∧ (j,i) ∉ s.2)

theorem edge_iff (s : GraphInput) (i j : Fin s.1) :
    edge s i j = true ↔ (graph s).Adj i j := by
  rw [edge,decide_eq_true_eq,adjacent]
  simp [Fin.val_inj]

theorem edge_prim {γ : Type*} [Primcodable γ] {s : γ → GraphInput} {i j : γ → ℕ}
    (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => edge (s a) (i a) (j a)) := by
  have h := (Primrec.eq.comp hi hj).not.and
    ((membership_prim (snd.comp hs) (hi.pair hj)).not.and
      (membership_prim (snd.comp hs) (hj.pair hi)).not)
  exact h.decide

def unionEdge (s t : GraphInput) (x y : ℕ ⊕ ℕ) : Bool :=
  Sum.casesOn x
    (fun i => Sum.casesOn y (edge s i) (fun _ => false))
    (fun i => Sum.casesOn y (fun _ => false) (edge t i))

theorem unionEdge_prim {γ : Type*} [Primcodable γ] {s t : γ → GraphInput}
    {x y : γ → ℕ ⊕ ℕ} (hs : Primrec s) (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => unionEdge (s a) (t a) (x a) (y a)) :=
  sumCasesOn hx (Primrec₂.mk (sumCasesOn (hy.comp fst)
    (Primrec₂.mk (edge_prim (hs.comp (fst.comp fst)) (snd.comp fst) snd))
    (Primrec₂.const false))) (Primrec₂.mk (sumCasesOn (hy.comp fst)
      (Primrec₂.const false)
      (Primrec₂.mk (edge_prim (ht.comp (fst.comp fst)) (snd.comp fst) snd))))

def join (s t : GraphInput) :=
  Encoder.render ((List.range s.1).map Sum.inl ++ (List.range t.1).map Sum.inr)
    (unionEdge s t)

theorem join_prim : Primrec₂ join :=
  Primrec₂.mk (Encoder.render_prim (e := fun z => unionEdge z.1 z.2)
    (list_append.comp (PR.map (list_range.comp (fst.comp fst)) sumInl)
      (PR.map (list_range.comp (fst.comp snd)) sumInr))
    (unionEdge_prim (fst.comp fst) (snd.comp fst) (fst.comp snd) (snd.comp snd)))

theorem join_profile {s t : GraphInput} (ha : IsLeast (rankSet K (graph s) n) a)
    (hb : IsLeast (rankSet K (graph t) n) b) : IsLeast (rankSet K (graph (join s t)) n) (a+b) := by
  have hi : Function.Injective (Sum.map (@Fin.val s.1) (@Fin.val t.1)) := by
    intro i j h
    cases i <;> cases j <;> simp [Fin.val_inj] at h ⊢ <;> exact h
  have he (i j : Fin s.1 ⊕ Fin t.1) :
      unionEdge s t (Sum.map Fin.val Fin.val i) (Sum.map Fin.val Fin.val j) = true ↔
        (graph s ⊕g graph t).Adj i j := by
    rcases i with i|i <;> rcases j with j|j
    · exact edge_iff s i j
    · simp [unionEdge]
    · simp [unionEdge]
    · exact edge_iff t i j
  rw [join,← Encoder.rendered_rank ((Lists.range _).sum (Lists.range _)) hi he K n]
  exact disjoint ha hb

end
end RankUniversal.Graphs.Strict
