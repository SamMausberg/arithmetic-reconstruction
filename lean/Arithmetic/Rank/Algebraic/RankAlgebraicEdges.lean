import Arithmetic.Rank.Algebraic.RankAlgebraicPath

/-!
Partial-injection calculus for the path model. Left extension at a
specified edge commutes with right extension by a distinguished loop
even at the truncation boundary. The left extension images partition
the nonempty paths of each source.
-/
namespace RankAlgebraic.Recurrence.Path
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] {S : Recurrence ι} {k : ℕ}

theorem keep_partial (i : ι) : Partial (keep (S := S) (k := k) i) := by
  intro x y z hx hy
  unfold keep at hx hy
  split at hx <;> split at hy <;> simp_all

theorem shift_partial (i : ι) : Partial (shift (S := S) (k := k) i) := by
  intro x y z hx hy
  unfold shift at hx hy
  split at hx
  next h =>
    split at hy
    next h' =>
      have he := Option.some.inj (hx.trans hy.symm)
      have ht := congrArg Path.tip he
      change x.tip = y.tip at ht
      have hl : x.edges ++ [S.loop x.tip] = y.edges ++ [S.loop y.tip] :=
        congrArg Path.edges he
      rw [ht] at hl
      exact Path.ext ht (List.append_cancel_right hl)
    next => contradiction
  next => contradiction

theorem match_edges {i : ι} {a b : S.Slot i} {x y z : S.Path k}
    (hx : prepend i a x = some z) (hy : prepend i b y = some z) :
    a = b ∧ x = y := by
  unfold prepend at hx hy
  split at hx
  next =>
    split at hy
    next =>
      have he := Option.some.inj (hx.trans hy.symm)
      have ht := congrArg Path.tip he
      change x.tip = y.tip at ht
      have hl : (⟨i,a⟩ : S.Edge) :: x.edges = ⟨i,b⟩ :: y.edges := congrArg Path.edges he
      obtain ⟨ha,hp⟩ := List.cons.inj hl
      exact ⟨eq_of_heq (Sigma.mk.inj ha).2,Path.ext ht hp⟩
    next => contradiction
  next => contradiction

theorem prepend_partial (i : ι) (a : S.Slot i) : Partial (prepend (k := k) i a) :=
  fun hx hy => (match_edges hx hy).2

theorem origin {i : ι} {a : S.Slot i} {x y : S.Path k}
    (h : prepend i a x = some y) : y.start = i ∧ y ≠ root S k i := by
  unfold prepend at h
  split at h
  next =>
    rw [←Option.some.inj h]
    exact ⟨rfl,fun he => List.cons_ne_nil _ _ (congrArg Path.edges he)⟩
  next => contradiction

theorem incoming (i : ι) (y : S.Path k) (hs : y.start = i) (hn : y ≠ root S k i) :
    ∃ (a : S.Slot i) (x : S.Path k), prepend i a x = some y := by
  rcases y with ⟨t,(_|⟨⟨j,a⟩,p⟩),hv,hb⟩
  · exact False.elim (hn (Path.ext hs rfl))
  · change j = i at hs
    subst j
    let x : S.Path k := ⟨t,p,hv.2,(Nat.le_succ p.length).trans hb⟩
    have hr : x.ready a.1 := ⟨hv.1,hb⟩
    exact ⟨a,x,by rw [prepend,dif_pos hr]; rfl⟩

theorem no_back {i : ι} (a : S.Slot i) (y : S.Path k)
    (h : ¬ ∃ x, prepend i a x = some y) : reverse (prepend i a) y = none :=
  dif_neg h

theorem off_edge {i : ι} {a b : S.Slot i} {x y : S.Path k}
    (ha : a ≠ b) (hy : prepend i b x = some y) :
    reverse (prepend i a) y = none :=
  no_back a y (fun ⟨_,h⟩ => ha (match_edges h hy).1)

theorem commute (i : ι) (a : S.Slot i) (x : S.Path k) :
    (prepend i a x).bind (shift i) = (shift a.1 x).bind (prepend i a) := by
  by_cases h : x.ready a.1
  · rw [prepend,dif_pos h,shift,dif_pos h,Option.bind_some,Option.bind_some]
    rw [shift,prepend]
    have hr : (x.addEnd h.2).ready a.1 ↔ x.edges.length+1 < k := by
      simp [h.1]
    by_cases hh : x.edges.length+1 < k
    · rw [dif_pos ((ready_addFront i a x h).mpr hh),dif_pos (hr.mpr hh)]
      rfl
    · rw [dif_neg (mt (ready_addFront i a x h).mp hh),dif_neg (mt hr.mp hh)]
  · rw [prepend,dif_neg h,shift,dif_neg h]
    rfl

end
end RankAlgebraic.Recurrence.Path
