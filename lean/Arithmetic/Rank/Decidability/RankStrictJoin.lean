import Arithmetic.Rank.Decidability.RankStrictDefect

/-!
Adding all cross edges takes the maximum of the two minimum fitting
ranks at each common block size. The upper bound uses factorizations
of equal inner dimension, with their cross products left unconstrained.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 Primrec
noncomputable section

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β]

def linked (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl i, .inl j => G.Adj i j
    | .inr i, .inr j => H.Adj i j
    | _, _ => True
  symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless i := by cases i <;> simp

variable {G : SimpleGraph α} {H : SimpleGraph β} {n a b : ℕ}

theorem linked_profile (ha : IsLeast (rankSet K G n) a) (hb : IsLeast (rankSet K H n) b) :
    IsLeast (rankSet K (linked G H) n) (max a b) := by
  constructor
  · obtain ⟨A,hA,rfl⟩ := ha.1
    obtain ⟨B,hB,rfl⟩ := hb.1
    let c := max A.rank B.rank
    obtain ⟨AL,AR,h₁⟩ := (factored (γ := Fin c) A).mp
      (by rw [Fintype.card_fin]; exact le_max_left _ _)
    obtain ⟨BL,BR,h₂⟩ := (factored (γ := Fin c) B).mp
      (by rw [Fintype.card_fin]; exact le_max_right _ _)
    let L : Matrix ((α ⊕ β) × Fin n) (Fin c) K := Matrix.of fun i j =>
      Sum.elim (fun v => AL (v,i.2) j) (fun v => BL (v,i.2) j) i.1
    let R : Matrix (Fin c) ((α ⊕ β) × Fin n) K := Matrix.of fun i j =>
      Sum.elim (fun v => AR i (v,j.2)) (fun v => BR i (v,j.2)) j.1
    have hh₁ (i j : α) (u v : Fin n) :
        (L*R) (.inl i,u) (.inl j,v) = A (i,u) (j,v) := by
      rw [h₁]
      rfl
    have hh₂ (i j : β) (u v : Fin n) :
        (L*R) (.inr i,u) (.inr j,v) = B (i,u) (j,v) := by
      rw [h₂]
      rfl
    refine ⟨L*R,⟨?_,?_⟩,le_antisymm (NCPoly.rank_of_factor rfl) ?_⟩
    · rintro (i|i) u v
      · exact (hh₁ i i u v).trans (hA.1 i u v)
      · exact (hh₂ i i u v).trans (hB.1 i u v)
    · rintro (i|i) (j|j) hne hno u v
      · exact (hh₁ i j u v).trans (hA.2 i j (fun h => hne (congrArg Sum.inl h)) hno u v)
      · exact False.elim (hno trivial)
      · exact False.elim (hno trivial)
      · exact (hh₂ i j u v).trans (hB.2 i j (fun h => hne (congrArg Sum.inr h)) hno u v)
    · let f := Prod.map (@Sum.inl α β) (id : Fin n → Fin n)
      let g := Prod.map (@Sum.inr α β) (id : Fin n → Fin n)
      have h₃ : (L*R).submatrix f f = A := by ext ⟨i,u⟩ ⟨j,v⟩; exact hh₁ i j u v
      have h₄ : (L*R).submatrix g g = B := by ext ⟨i,u⟩ ⟨j,v⟩; exact hh₂ i j u v
      exact max_le (h₃ ▸ Postfix.sampled_le (L*R) f f) (h₄ ▸ Postfix.sampled_le (L*R) g g)
  · rintro _ ⟨M,hM,rfl⟩
    let f := Prod.map (@Sum.inl α β) (id : Fin n → Fin n)
    let g := Prod.map (@Sum.inr α β) (id : Fin n → Fin n)
    have hA : FitsGraph G (M.submatrix f f) :=
      ⟨fun i => hM.1 (.inl i),fun i j hn he =>
        hM.2 (.inl i) (.inl j) (fun h => hn (Sum.inl.inj h)) he⟩
    have hB : FitsGraph H (M.submatrix g g) :=
      ⟨fun i => hM.1 (.inr i),fun i j hn he =>
        hM.2 (.inr i) (.inr j) (fun h => hn (Sum.inr.inj h)) he⟩
    exact max_le ((ha.2 ⟨_,hA,rfl⟩).trans (Postfix.sampled_le M f f))
      ((hb.2 ⟨_,hB,rfl⟩).trans (Postfix.sampled_le M g g))

def linkEdge (s t : GraphInput) (x y : ℕ ⊕ ℕ) : Bool :=
  Sum.casesOn x
    (fun i => Sum.casesOn y (edge s i) (fun _ => true))
    (fun i => Sum.casesOn y (fun _ => true) (edge t i))

theorem linkEdge_prim {γ : Type*} [Primcodable γ] {s t : γ → GraphInput}
    {x y : γ → ℕ ⊕ ℕ} (hs : Primrec s) (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => linkEdge (s a) (t a) (x a) (y a)) :=
  sumCasesOn hx (Primrec₂.mk (sumCasesOn (hy.comp fst)
    (Primrec₂.mk (edge_prim (hs.comp (fst.comp fst)) (snd.comp fst) snd))
    (Primrec₂.const true))) (Primrec₂.mk (sumCasesOn (hy.comp fst)
      (Primrec₂.const true)
      (Primrec₂.mk (edge_prim (ht.comp (fst.comp fst)) (snd.comp fst) snd))))

def link (s t : GraphInput) :=
  Encoder.render ((List.range s.1).map Sum.inl ++ (List.range t.1).map Sum.inr)
    (linkEdge s t)

theorem link_prim : Primrec₂ link :=
  Primrec₂.mk (Encoder.render_prim (e := fun z => linkEdge z.1 z.2)
    (list_append.comp (PR.map (list_range.comp (fst.comp fst)) sumInl)
      (PR.map (list_range.comp (fst.comp snd)) sumInr))
    (linkEdge_prim (fst.comp fst) (snd.comp fst) (fst.comp snd) (snd.comp snd)))

theorem link_profile {s t : GraphInput} (ha : IsLeast (rankSet K (graph s) n) a)
    (hb : IsLeast (rankSet K (graph t) n) b) : IsLeast (rankSet K (graph (link s t)) n) (max a b) := by
  have hi : Function.Injective (Sum.map (@Fin.val s.1) (@Fin.val t.1)) := by
    intro i j h
    cases i <;> cases j <;> simp [Fin.val_inj] at h ⊢ <;> exact h
  have he (i j : Fin s.1 ⊕ Fin t.1) :
      linkEdge s t (Sum.map Fin.val Fin.val i) (Sum.map Fin.val Fin.val j) = true ↔
        (linked (graph s) (graph t)).Adj i j := by
    rcases i with i|i <;> rcases j with j|j
    · exact edge_iff s i j
    · exact iff_of_true rfl trivial
    · exact iff_of_true rfl trivial
    · exact edge_iff t i j
  rw [link,← Encoder.rendered_rank ((Lists.range _).sum (Lists.range _)) hi he K n]
  exact linked_profile ha hb

end
end RankUniversal.Graphs.Strict
