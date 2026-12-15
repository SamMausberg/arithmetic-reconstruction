import Arithmetic.Rank.Rational.KneserLift

/-! Passing between idempotent representations and matrix rank. -/
namespace RankGap.Kneser
open Module Transfer Graph922
noncomputable section

variable {α K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {G : SimpleGraph α} {d r : ℕ}

/-- Representation in dimension at most the dimension of the ambient space. -/
structure Model (G : SimpleGraph α) (d : ℕ) (P : α → End K W) : Prop where
  id : ∀ i, P i * P i = P i
  rank : ∀ i, rk (P i) = d
  zero : ∀ i j, i ≠ j → ¬G.Adj i j → P i * P j = 0

theorem model_of_match [FiniteDimensional K W] (v : α → Vertex K (Fin d → K) W)
    (h : Matches G v) : Model G d (fun i => (v i).P) where
  id i := (v i).P_id
  rank i := by rw [rk_vertex,finrank_pi,Fintype.card_fin]
  zero i j he hn := Vertex.P_zero (h i j he hn)

theorem forbidden {a b : Vertex K V W} (h : a.P * b.P = 0) : a.forbids b := by
  intro v
  apply a.Q_inj
  have he : b.P (b.Q v) = b.Q v := congrArg b.Q (b.diag v)
  change a.P (b.Q v) = a.Q 0
  rw [← he,← End.mul_apply,h,LinearMap.zero_apply,map_zero]

variable [FiniteDimensional K W]

theorem vertex_for {P : End K W} (h : P*P=P) (hr : rk P = d) :
    ∃ v : Vertex K (Fin d → K) W, v.P = P := by
  let U := LinearMap.range P
  let e := LinearEquiv.ofFinrankEq (Fin d → K) U
    (by rw [finrank_pi,Fintype.card_fin]; exact hr.symm)
  have he (u : U) : P.rangeRestrict u = u := by
    obtain ⟨_,x,rfl⟩ := u
    exact Subtype.ext (LinearMap.congr_fun h x)
  refine ⟨⟨U.subtype ∘ₗ e.toLinearMap,e.symm.toLinearMap ∘ₗ P.rangeRestrict,?_⟩,?_⟩
  · intro x
    change e.symm (P.rangeRestrict (e x)) = x
    rw [he,e.symm_apply_apply]
  · apply LinearMap.ext
    intro x
    change (e (e.symm (P.rangeRestrict x))).val = P x
    rw [e.apply_symm_apply]
    rfl

variable [Fintype α] {P : α → End K W}

theorem Model.upper (h : Model G d P) :
    ∃ t ∈ rankSet K G d, t ≤ finrank K W := by
  choose v hv using fun i => vertex_for (h.id i) (h.rank i)
  have hh : Matches G v := by
    intro i j he hn
    apply forbidden
    rw [hv,hv]
    exact h.zero _ _ he hn
  obtain ⟨M,hm,hr⟩ := upper_from_factors v hh (N:=d) (by simp)
  exact ⟨_,⟨M,hm,rfl⟩,hr⟩

theorem Model.inside (h : Model G d P) (T : End K W) (hs : ∀ i, T * P i = P i) :
    ∃ t ∈ rankSet K G d, t ≤ rk T := by
  choose v hv using fun i => vertex_for (h.id i) (h.rank i)
  let U := LinearMap.range T
  have hq (i : α) (x) : (v i).Q x ∈ U := by
    refine ⟨(v i).Q x,?_⟩
    have he : P i ((v i).Q x) = (v i).Q x := by
      rw [← hv]
      exact congrArg _ ((v i).diag x)
    rw [← he,← End.mul_apply, hs]
  let u (i : α) : Vertex K (Fin d → K) U := {
    Q := (v i).Q.codRestrict U (hq i)
    L := (v i).L ∘ₗ U.subtype
    diag := (v i).diag }
  have hh : Matches G u := by
    intro i j he hn
    have hf : (v i).forbids (v j) := forbidden (show (v i).P * (v j).P = 0 by rw [hv,hv]; exact h.zero _ _ he hn)
    exact hf
  obtain ⟨M,hm,hr⟩ := upper_from_factors u hh (N:=d) (by simp)
  exact ⟨_,⟨M,hm,rfl⟩,hr⟩

theorem subproj (T : End K W) (ht : T*T=T) (hr : d ≤ rk T) :
    ∃ R : End K W, R*R = R ∧ rk R = d ∧ T*R = R ∧ R*T = R := by
  let U := LinearMap.range T
  let V := Fin d → K
  let S := Fin (rk T - d) → K
  let e : (V × S) ≃ₗ[K] U := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod]
    change finrank K (Fin d → K) + finrank K (Fin (rk T - d) → K) = rk T
    rw [finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
    omega)
  have he (u : U) : T.rangeRestrict u = u := by
    obtain ⟨_,x,rfl⟩ := u
    exact Subtype.ext (LinearMap.congr_fun ht x)
  let a : Vertex K V W := {
    Q := U.subtype ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl K V S
    L := LinearMap.fst K V S ∘ₗ e.symm.toLinearMap ∘ₗ T.rangeRestrict
    diag := by
      intro x
      change (e.symm (T.rangeRestrict (e (x,0)))).1 = x
      rw [he,e.symm_apply_apply] }
  refine ⟨a.P,a.P_id,by rw [rk_vertex]; simp [V],?_,?_⟩
  · apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (he (e (a.L x,0)))
  · apply LinearMap.ext
    intro x
    exact congrArg (fun u : U => a.Q (e.symm u).1) (he (T.rangeRestrict x))

end
end RankGap.Kneser
