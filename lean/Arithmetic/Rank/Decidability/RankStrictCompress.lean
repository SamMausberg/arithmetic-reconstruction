import Arithmetic.Rank.Decidability.RankStrictPair

/-!
The lower bound for the strong product by compression onto independent
rows and columns of each principal fibre. The finite-size inequality
retains the full composite minimum-rank profile.
-/
namespace RankUniversal.Graphs.Strict
open Module RankGap.Graph922 RankGap.Profiles
noncomputable section

variable {K α β : Type*} [Field K]

def strong (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.Adj p.2 q.2)
  symm _ _ h := ⟨h.1.symm,h.2.1.imp Eq.symm G.adj_symm,h.2.2.imp Eq.symm H.adj_symm⟩
  loopless _ h := h.1 rfl

variable [Fintype α] [Fintype β]

theorem compression (M : Matrix α α K) {d : ℕ} (hd : d ≤ M.rank) :
    ∃ A : Matrix (Fin d) α K, ∃ B : Matrix α (Fin d) K, A*M*B = 1 := by
  classical
  let T := M.toLin'
  let Q := LinearMap.range T
  let e : Q ≃ₗ[K] (Fin M.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin]; rfl)
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨h,hh⟩ := Q.subtype.exists_leftInverse_of_injective Q.ker_subtype
  let L := e.toLinearMap.comp h
  let R := g.comp e.symm.toLinearMap
  have hf : (L.comp T).comp R = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hg' : T.rangeRestrict (g (e.symm x)) = e.symm x :=
      congrArg (fun F => F (e.symm x)) hg
    have hh' : h (T (g (e.symm x))) = T.rangeRestrict (g (e.symm x)) :=
      congrArg (fun F => F (T.rangeRestrict (g (e.symm x)))) hh
    change e (h (T (g (e.symm x)))) = x
    rw [hh',hg',e.apply_symm_apply]
  have hm := congrArg LinearMap.toMatrix' hf
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,
    show T = M.toLin' from rfl,LinearMap.toMatrix'_toLin'] at hm
  let f := Fin.castLE hd
  refine ⟨(LinearMap.toMatrix' L).submatrix f id,(LinearMap.toMatrix' R).submatrix id f,?_⟩
  have hx := congrArg (fun B => B.submatrix f f) hm
  dsimp only at hx
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id] at hx
  rw [show M.submatrix id id = M from rfl] at hx
  rw [hx]
  ext i j
  simp [Matrix.one_apply,f,(Fin.castLE_injective hd).eq_iff]

variable {n : ℕ} (G : SimpleGraph α) (H : SimpleGraph β)

theorem strong_compress (M : Matrix ((α×β) × Fin n) ((α×β) × Fin n) K)
    (hM : FitsGraph (strong G H) M) :
    least K G (least K H n) ≤ M.rank := by
  classical
  let d := least K H n
  let f (i : α) (p : β × Fin n) := ((i,p.1),p.2)
  let S (i j : α) := M.submatrix (f i) (f j)
  have fits (i : α) : FitsGraph H (S i i) := by
    refine ⟨fun j => hM.1 (i,j),?_⟩
    intro j k hne hno
    exact hM.2 (i,j) (i,k) (fun h => hne (congrArg Prod.snd h)) (fun h =>
      h.2.2.elim hne hno)
  choose L R hLR using fun i => compression (S i i)
    ((minimum K H n).2 ⟨_,fits i,rfl⟩)
  let A : Matrix (α × Fin d) ((α×β) × Fin n) K := Matrix.of fun i j =>
    if j.1.1 = i.1 then L i.1 i.2 (j.1.2,j.2) else 0
  let B : Matrix ((α×β) × Fin n) (α × Fin d) K := Matrix.of fun i j =>
    if i.1.1 = j.1 then R j.1 (i.1.2,i.2) j.2 else 0
  have hA (i j : α) (u : Fin d) (v : β × Fin n) :
      (A*M) (i,u) (f j v) = (L i*S i j) u v := by
    simp [A,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,S,f]
  have hB (i j : α) (u v : Fin d) :
      (A*M*B) (i,u) (j,v) = (L i*S i j*R j) u v := by
    simp [B,Matrix.mul_apply (M := A*M),Matrix.mul_apply (M := L i * S i j),
      Fintype.sum_prod_type,mul_ite,←hA,f]
  have hfit : FitsGraph G (A*M*B) := by
    constructor
    · intro i u v
      rw [hB,hLR,Matrix.one_apply]
    · intro i j hne hno u v
      have hz : S i j = 0 := by
        ext ⟨a,u⟩ ⟨b,v⟩
        exact hM.2 (i,a) (j,b) (fun h => hne (congrArg Prod.fst h))
          (fun h => h.2.1.elim hne hno) u v
      rw [hB,hz,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
  exact ((minimum K G d).2 ⟨_,hfit,rfl⟩).trans
    ((Matrix.rank_mul_le_left (A*M) B).trans (Matrix.rank_mul_le_right A M))

end
end RankUniversal.Graphs.Strict
