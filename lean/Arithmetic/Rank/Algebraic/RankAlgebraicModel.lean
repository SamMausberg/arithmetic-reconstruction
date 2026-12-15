import Arithmetic.Rank.Algebraic.RankAlgebraicEdges

/-!
Linear identities for the path model in an arbitrary basis indexed by
paths. Only the cover equations have nonzero errors. Each is the
coordinate projection onto one empty path.
-/
namespace RankAlgebraic.Recurrence.Path
open RankGap.Transfer Module LinearMap
noncomputable section
open scoped Classical
variable {ι K W : Type*} [Fintype ι] [Field K] [AddCommGroup W] [Module K W]
  {S : Recurrence ι} {k : ℕ} (b : Basis (S.Path k) K W)

def model : S.System K W where
  E i := act b (keep i)
  T i := act b (shift i)
  U i a := act b (prepend i a)
  J i a := act b (reverse (prepend i a))
  A i a := act b (prepend i a) * act b (reverse (shift a.1))
  B i a := act b (shift a.1) * act b (reverse (prepend i a))

@[simp] theorem model_E (i : ι) (y : S.Path k) :
    (model b).E i (b y) = if y.start = i then b y else 0 := by
  by_cases h : y.start = i <;> simp [model,keep,h,vector]

theorem total : ∑ i, (model b).E i = 1 := by
  apply b.ext
  intro y
  simp

theorem projections (i j : ι) :
    (model b).E i * (model b).E j = if i = j then (model b).E i else 0 := by
  apply b.ext
  intro y
  by_cases h : y.start = j
  · by_cases h₁ : i = j <;> simp [End.mul_apply,h,h₁,eq_comm]
  · by_cases h' : i = j
    · subst i
      simp [End.mul_apply,h]
    · simp [End.mul_apply,h,h']

theorem domain (i : ι) : (model b).T i = (model b).T i * (model b).E i := by
  apply b.ext
  intro y
  rw [End.mul_apply,model_E]
  by_cases h : y.start = i
  · rw [if_pos h]
  · have hr : ¬ y.ready i := fun hy => h hy.1
    simp [model,shift,h,hr,vector]

theorem supported (i : ι) (a : S.Slot i) :
    (model b).E i * (model b).U i a = (model b).U i a := by
  apply b.ext
  intro y
  rw [End.mul_apply]
  change (model b).E i (act b (prepend i a) (b y)) = act b (prepend i a) (b y)
  rw [act_basis]
  cases he : prepend i a y with
  | none => simp [vector]
  | some x => simp [vector,(origin he).1]

theorem forward (i : ι) (a : S.Slot i) :
    (model b).U i a = (model b).A i a * (model b).T a.1 := by
  apply b.ext
  intro y
  by_cases hy : y.ready a.1
  · have he : shift a.1 y = some (y.addEnd hy.2) := dif_pos hy
    have hr := Partial.back (shift_partial _) he
    simp only [model,End.mul_apply,act_basis,he,vector,hr]
  · have he : shift a.1 y = none := dif_neg hy
    have hu : prepend i a y = none := dif_neg hy
    simp [model,End.mul_apply,act_basis,he,hu,vector]

theorem backward (i : ι) (a c : S.Slot i) :
    (model b).B i a * (model b).U i c = if a = c then (model b).T c.1 else 0 := by
  apply b.ext
  intro y
  cases he : prepend i c y with
  | some x =>
    by_cases ha : a = c
    · subst a
      have hr := Partial.back (prepend_partial i c) he
      simp [model,End.mul_apply,he,hr,vector]
    · have hr := off_edge ha he
      simp [model,End.mul_apply,he,hr,ha,vector]
  | none =>
    have h : ¬ y.ready c.1 := by
      intro h
      rw [prepend,dif_pos h] at he
      contradiction
    have ht : shift c.1 y = none := dif_neg h
    by_cases ha : a = c
    · subst a
      simp [model,End.mul_apply,he,ht,vector]
    · simp [model,End.mul_apply,he,ha,vector]

theorem intertwine (i : ι) (a : S.Slot i) :
    (model b).T i * (model b).U i a = (model b).U i a * (model b).T a.1 := by
  simp only [model,act_bind,commute]

theorem cover (i : ι) :
    (model b).E i - ∑ a, (model b).U i a * (model b).J i a =
      point b (root S k i) := by
  apply b.ext
  intro y
  rw [LinearMap.sub_apply,model_E,LinearMap.sum_apply,point_basis]
  by_cases h : y.start = i ∧ y ≠ root S k i
  · obtain ⟨a,x,hx⟩ := incoming i y h.1 h.2
    have hr := Partial.back (prepend_partial i a) hx
    rw [if_pos h.1,if_neg h.2,Finset.sum_eq_single a]
    · simp [model,End.mul_apply,hr,hx,vector]
    · intro c _ hc
      have hz := off_edge hc hx
      simp [model,End.mul_apply,hz,vector]
    · simp
  · have hu (a : S.Slot i) : reverse (prepend i a) y = none :=
      no_back a y (fun ⟨_,hx⟩ => h (origin hx))
    rw [Finset.sum_eq_zero]
    · by_cases hs : y.start = i
      · rw [if_pos hs,if_pos (by by_contra hn; exact h ⟨hs,hn⟩),sub_zero]
      · have hn : y ≠ root S k i := fun he => hs (he ▸ rfl)
        simp [hs,hn]
    · intro a _
      simp [model,End.mul_apply,hu,vector]

theorem good [FiniteDimensional K W] : (model b).Good 1 := by
  refine ⟨?_,fun i j => ?_,fun i => ?_,fun i => ?_,fun i a => ?_,fun i a => ?_,
    fun i a c => ?_,fun i a => ?_⟩
  · rw [total]
    exact (Near.refl _).mono (by omega)
  · rw [projections]
    exact (Near.refl _).mono (by omega)
  · exact (show Near _ _ 0 from by rw [← domain]; exact Near.refl _).mono (by omega)
  · rw [Near,cover]
    exact point_rank _ _
  · rw [supported]
    exact (Near.refl _).mono (by omega)
  · rw [← forward]
    exact (Near.refl _).mono (by omega)
  · rw [backward]
    exact (Near.refl _).mono (by omega)
  · rw [intertwine]
    exact (Near.refl _).mono (by omega)

end
end RankAlgebraic.Recurrence.Path
