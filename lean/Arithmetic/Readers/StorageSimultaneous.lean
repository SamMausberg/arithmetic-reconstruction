import Arithmetic.Readers.StorageTight

/-!
A common linear form can pass two nonvanishing tests over any field.
Applying this to the tight subsets allows one more shared measurement
without losing feasibility.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma separating_form {L M : Submodule K V} (h : ¬M ≤ L) :
    ∃ f : V →ₗ[K] K, L ≤ LinearMap.ker f ∧ ¬M ≤ LinearMap.ker f := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp h
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nx inferInstance
  refine ⟨f,?_,fun p => hf (p hx)⟩
  intro y hy
  have a : f y ∈ L.map f := ⟨y,hy,rfl⟩
  rw [hf'] at a
  exact a

lemma two_forms {L M N : Submodule K V} (h : ¬M ≤ L) (k : ¬N ≤ L) :
    ∃ f : V →ₗ[K] K, L ≤ LinearMap.ker f ∧ ¬M ≤ LinearMap.ker f ∧ ¬N ≤ LinearMap.ker f := by
  obtain ⟨f,fl,fm⟩ := separating_form h
  obtain ⟨g,gl,gn⟩ := separating_form k
  by_cases p : N ≤ LinearMap.ker f
  · by_cases q : M ≤ LinearMap.ker g
    · refine ⟨f+g,?_,?_,?_⟩
      · intro x hx
        change f x + g x = 0
        rw [show f x = 0 from fl hx,show g x = 0 from gl hx,add_zero]
      · intro a
        apply fm
        intro x hx
        have b : f x + g x = 0 := a hx
        rw [show g x = 0 from q hx,add_zero] at b
        exact b
      · intro a
        apply gn
        intro x hx
        have b : f x + g x = 0 := a hx
        rw [show f x = 0 from p hx,zero_add] at b
        exact b
    · exact ⟨g,gl,q,gn⟩
  · exact ⟨f,fl,fm,p⟩

variable [DecidableEq I]

def pairKernel (A : I → Submodule K V) (e : I × I) :=
  if e.1 = e.2 then ⊤ else A e.1 ⊔ A e.2

def incident (i : I) (e : I × I) := i = e.1 ∨ i = e.2

def rowCount (x : I × I → ℕ) (i : I) (e : I × I) :=
  if incident i e then x e else 0

def trim (G : I → Submodule K V) (e : I × I) (f : V →ₗ[K] K) (i : I) :=
  if incident i e then G i ⊓ LinearMap.ker f else G i

omit [DecidableEq I] in
lemma incident_left (e : I × I) : incident e.1 e := Or.inl rfl
omit [DecidableEq I] in
lemma incident_right (e : I × I) : incident e.2 e := Or.inr rfl

lemma incident_le {i : I} {e : I × I} (A : I → Submodule K V) (h : incident i e) :
    A i ≤ pairKernel A e := by
  unfold pairKernel
  split
  · exact le_top
  · rcases h with rfl|rfl
    · exact le_sup_left
    · exact le_sup_right

lemma row_plus {i : I} {e : I × I} (x : I × I → ℕ) (h : incident i e) :
    rowCount (PolyRank.plusOne x e) i = PolyRank.plusOne (rowCount x i) e := by
  ext t
  by_cases ht : t=e
  · subst t
    simp [rowCount,PolyRank.plusOne,h]
  · simp [rowCount,PolyRank.plusOne,ht]

lemma row_none {i : I} {e : I × I} (x : I × I → ℕ) (h : ¬incident i e) :
    rowCount (PolyRank.plusOne x e) i = rowCount x i := by
  ext t
  by_cases ht : t=e
  · subst t
    simp [rowCount,h]
  · simp [rowCount,PolyRank.plusOne,ht]

variable [Fintype I] [FiniteDimensional K V]

structure Layout (A G : I → Submodule K V) (x : I × I → ℕ) : Prop where
  active : ∀ i, A i ≤ G i
  feasible : ∀ i, Fillable (G i) (pairKernel A) (rowCount x i)

lemma rd_drop {G : Submodule K V} {f : V →ₗ[K] K} (h : ¬G ≤ LinearMap.ker f) :
    rd (G ⊓ LinearMap.ker f) + 1 = rd G := by
  apply le_antisymm _ (one_form_bound f G)
  have p : G ⊓ LinearMap.ker f < G :=
    lt_of_le_not_ge inf_le_left (fun k => h (k.trans inf_le_right))
  unfold rd
  exact_mod_cast (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt p))

theorem Layout.peel {A G : I → Submodule K V} {x : I × I → ℕ} {e : I × I}
    (l : Layout A G (PolyRank.plusOne x e)) :
    ∃ f : V →ₗ[K] K, e.1 ≠ e.2 ∧ pairKernel A e ≤ LinearMap.ker f ∧
      rd (trim G e f e.1) + 1 = rd (G e.1) ∧ rd (trim G e f e.2) + 1 = rd (G e.2) ∧
      Layout A (trim G e f) x := by
  have p := l.feasible e.1
  have q := l.feasible e.2
  rw [row_plus x (incident_left e)] at p
  rw [row_plus x (incident_right e)] at q
  obtain ⟨M,ma,mp,mf⟩ := p.step
  obtain ⟨N,na,np,nf⟩ := q.step
  have ne : e.1 ≠ e.2 := fun h => mp (by simp [pairKernel,h])
  obtain ⟨f,fl,fm,fn⟩ := two_forms mp np
  refine ⟨f,ne,fl,?_,?_,?_,?_⟩
  · rw [trim,if_pos (incident_left _)]
    exact rd_drop (fun a => fm (ma.trans a))
  · rw [trim,if_pos (incident_right _)]
    exact rd_drop (fun a => fn (na.trans a))
  · intro i
    unfold trim
    split
    next hi => exact le_inf (l.active i) ((incident_le A hi).trans fl)
    · exact l.active i
  · intro i
    unfold trim
    split
    next hi =>
      rcases hi with rfl | rfl
      · exact mf f fm
      · exact nf f fn
    next hi =>
      have b := l.feasible i
      rw [row_none x hi] at b
      exact b

end ExactStorage
end
