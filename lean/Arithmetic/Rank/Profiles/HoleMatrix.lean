import Arithmetic.Rank.Profiles.HoleFlatten

/-! An ordinary scalar partial matrix. Its entries are either known
scalars or independent blanks. Its shape and entries do not involve N. -/
noncomputable section
namespace IndependentHoles.Layout
open Module Sum RankGap.Transfer NCPoly
variable {K R C G E I : Type} [Field K] [AddCommGroup E] [Module K E]

abbrev Fillings (K I R C G E : Type) [Field K] [AddCommGroup E] [Module K E] :=
  Rows I R C G → Cols I R C G → End K E

def localSlots (H : Fillings K I R C G E) (t : I) : Slots K R C G E :=
  fun r j => H (inr (t,r)) (t,j)

def fromSlots (H : Fillings K I R C G E) (t : I) := read (localSlots H t)

theorem fromSlots_onto : Function.Surjective
    (fromSlots : Fillings K I R C G E → I → Blanks K R C G E) := by
  intro q
  refine ⟨Sum.elim (fun _ _ => 0) (fun a b => write (q a.1) a.2 b.2),?_⟩
  exact funext fun t => read_write (q t)

variable [DecidableEq R] [DecidableEq C] [DecidableEq G] [DecidableEq I]

def shared (i : R) : Col R C G → Option K :=
  Sum.elim (fun _ => some 0) (Sum.elim (fun j => some (if j=i then -1 else 0))
    (fun _ => some 0))

def pattern (L : Pencil K R C G) : Matrix (Rows I R C G) (Cols I R C G) (Option K) :=
  Matrix.of (Sum.elim (fun i j => shared i j.2)
    (fun r j => if j.1 = r.1 then cell L r.2 j.2 else some 0))

variable [Fintype I] [Fintype R] [Fintype C] [Fintype G]

def evaluate {X Y : Type} [Fintype Y] (M : Matrix X Y (Option K)) (H : X → Y → End K E) :=
  blockOp (fun r j => value (M r j) (H r j))

omit [DecidableEq I] [DecidableEq G] [DecidableEq C] in
theorem shared_action (i : R) (p : Pivots R C G E) (v : Columns C E)
    (s : Col R C G → End K E) :
    (∑ j, value (shared i j) (s j) (input p v j)) = -p.2.1 i := by
  simp [Col,Fintype.sum_sum_type,shared,value_some,input,ite_smul]

set_option maxHeartbeats 700000 in
theorem action (L : Pencil K R C G) (H : Fillings K I R C G E) :
    (evaluate (pattern L) H).comp columns = rows.comp (completion L (fromSlots H)) := by
  apply LinearMap.ext
  intro x
  funext r
  rw [LinearMap.comp_apply,evaluate,blockOp_apply,Fintype.sum_prod_type]
  rcases r with i | ⟨t,r⟩
  · change (∑ t : I, ∑ j, value (shared i j) (H (inl i) (t,j))
      (input (x.1 t) (x.2 t) j)) = _
    simp_rw [shared_action]
    change _ = ((strip (fun _ => common (K:=K)) (fun t => A L (fromSlots H t)) x.1).1 +
      (strip (fun _ => (0 : Columns C E →ₗ[K] (R → E)))
        (fun t => D L (fromSlots H t)) x.2).1) i
    rw [strip_apply,strip_apply]
    simp [common,Finset.sum_apply]
  · rw [Finset.sum_eq_single t]
    · simp only [pattern,Matrix.of_apply,Sum.elim_inr]
      exact cell_action L (localSlots H t) (x.1 t) (x.2 t) r
    · intro b _ hb
      simp [pattern,hb,value]
    · simp

theorem rank_eq (L : Pencil K R C G) (H : Fillings K I R C G E) :
    rk (evaluate (pattern L) H) = rk (completion L (fromSlots H)) := by
  let F := completion L (fromSlots H)
  let e := rows.comp (LinearMap.range F).subtype
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (rows_inj (K:=K) (I:=I) (R:=R) (C:=C) (G:=G) (E:=E) h)
  have hr := congrArg LinearMap.range (action L H)
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (columns_onto (K:=K) (I:=I) (R:=R) (C:=C) (G:=G) (E:=E))),
    LinearMap.range_comp] at hr
  have he := LinearMap.finrank_range_of_inj hi
  unfold e at he
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  unfold rk
  rw [hr]
  exact he

def ranks {X Y : Type} [Fintype Y] (M : Matrix X Y (Option K)) (N : ℕ) :=
  Set.range (fun H : X → Y → End K (Fin N → K) => rk (evaluate M H))

/-- One ordinary scalar partial matrix, independent of N, has the desired
profile. Each occurrence of none may be assigned its own endomorphism. -/
theorem scalar_profile (L : Pencil K R C G) (N : ℕ) :
    sInf (ranks (pattern (I:=Fin (copies R C)) L) N) =
      copies R C * width R C G * N + sInf (affineRanks L (Fin N → K)) := by
  rw [← independent_entries]
  have eq : ranks (pattern (I:=Fin (copies R C)) L) N =
      completedRanks L (Fin N → K) := by
    ext r
    constructor
    · rintro ⟨H,rfl⟩
      exact ⟨fromSlots H,(rank_eq L H).symm⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨H,rfl⟩ := fromSlots_onto q
      exact ⟨H,rank_eq L H⟩
  rw [eq]

end IndependentHoles.Layout
