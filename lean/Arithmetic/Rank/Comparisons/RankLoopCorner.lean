import Arithmetic.Rank.Comparisons.RankLoopRecovery

/-! A single pair of coordinate permutations recovers every embedded triple,
up to the same zero summands at the two vertices. -/
namespace RankLoop

theorem split_index {U D : Type} [Fintype D] (f : U → D) (h : Function.Injective f) :
    ∃ n, ∃ e : D ≃ U ⊕ Fin n, (∀ u, e.symm (.inl u) = f u) ∧
      (∀ i : Fin n, e.symm (.inr i) ∉ Set.range f) := by
  classical
  let p := fun d => d ∈ Set.range f
  let b := (Fintype.equivFin {d // ¬ p d}).symm
  let e := ((Equiv.ofInjective f h).sumCongr b).trans (Equiv.sumCompl p)
  exact ⟨_,e.symm,fun _ => rfl,fun i => (b i).property⟩

variable (K : Type*) [Field K] (U V : Type) [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]

theorem pull_corner : ∃ n k : ℕ, ∃ s : Slots U V ≃ U ⊕ Fin n,
    ∃ t : Slots U V ≃ V ⊕ Fin k,
    ∀ (A : Fin 3 → Matrix V U K) (i : Fin 3),
      Matrix.reindex t s (pull (embed A) i) = Matrix.fromBlocks (A i) 0 0 0 := by
  let f : U → Slots U V := fun u => (0,.inl u)
  let g : V → Slots U V := fun v => (0,.inr v)
  obtain ⟨n,s,sl,sr⟩ := split_index f (by intro i j; simp [f])
  obtain ⟨k,t,tl,tr⟩ := split_index g (by intro i j; simp [g])
  refine ⟨n,k,s,t,?_⟩
  intro A i
  have hz₁ (j : Fin k) (b : Slots U V) :
      pull (embed A) i (t.symm (.inr j)) b = 0 := by
    have hj := tr j
    generalize t.symm (.inr j) = a at hj ⊢
    rcases a with ⟨x,u|v⟩
    · rw [pull_embed]
      rcases b with ⟨y,w|z⟩ <;> simp
    · have hx : x ≠ 0 := by rintro rfl; exact hj ⟨v,rfl⟩
      simp [pull_embed,hx]
  have hz₂ (j : Fin n) (a : Slots U V) :
      pull (embed A) i a (s.symm (.inr j)) = 0 := by
    have hj := sr j
    generalize s.symm (.inr j) = b at hj ⊢
    rcases b with ⟨x,u|v⟩
    · have hx : x ≠ 0 := by rintro rfl; exact hj ⟨u,rfl⟩
      simp [pull_embed,hx]
    · rw [pull_embed]
      rcases a with ⟨y,w|z⟩ <;> simp
  ext (v|j) (u|l)
  · simp [tl,sl,g,f,pull_embed]
  · exact hz₂ l _
  · exact hz₁ j _
  · exact hz₁ j _

end RankLoop
