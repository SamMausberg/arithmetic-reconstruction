import Arithmetic.Rank.Profiles.NCBlocks

/-!
Realize any possible rank as the sum of the ranks of coordinate
projections. Factor an arbitrary linear map through their direct sum.
-/

namespace NCPoly
open RankGap.Transfer Module LinearMap
noncomputable section

variable {K W V σ τ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem allocate (s : Finset σ) (N r : ℕ) (hr : r ≤ s.card * N) :
    ∃ m : σ → ℕ, (∀ i, m i ≤ N) ∧ ∑ i ∈ s, m i = r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    simp only [Finset.card_empty,zero_mul,Nat.le_zero] at hr
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [hr]⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul] at hr
    let d := min r N
    have hs : r-d ≤ s.card * N := by unfold d; omega
    obtain ⟨m,hm,hsum⟩ := ih _ hs
    refine ⟨fun i => if i = a then d else m i,?_,?_⟩
    · intro i
      change (if i = a then d else m i) ≤ N
      split
      · exact min_le_right _ _
      · exact hm i
    · rw [Finset.sum_insert ha,if_pos rfl]
      have ht : (∑ i ∈ s, if i = a then d else m i) = ∑ i ∈ s, m i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact if_neg (by rintro rfl; exact ha hi)
      rw [ht,hsum,Nat.add_sub_of_le (min_le_left _ _)]

def cutoff (K : Type*) [Field K] (N m : ℕ) : End K (Fin N → K) where
  toFun x i := if i.val < m then x i else 0
  map_add' x y := by
    funext i
    rw [Pi.add_apply,Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    funext i
    rw [Pi.smul_apply,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

@[simp] theorem cutoff_apply (N m : ℕ) (x : Fin N → K) (i : Fin N) :
    cutoff K N m x i = if i.val < m then x i else 0 := rfl

theorem cutoff_square (K : Type*) [Field K] (N m : ℕ) :
    cutoff K N m * cutoff K N m = cutoff K N m := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases h : i.val < m <;> simp [End.mul_apply,h]

theorem cutoff_rank (K : Type*) [Field K] {N m : ℕ} (hm : m ≤ N) :
    rk (cutoff K N m) = m := by
  let f : (Fin m → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun x i => if h : i.val < m then x ⟨i.val,h⟩ else 0
      map_add' := by
        intro x y
        funext i
        rw [Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro c x
        funext i
        rw [Pi.smul_apply,RingHom.id_apply]
        split <;> simp }
  let g : (Fin N → K) →ₗ[K] (Fin m → K) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE hm i)
  have hgf : Function.LeftInverse g f := by
    intro x
    funext i
    change (if h : i.val < m then x ⟨i.val,h⟩ else 0) = x i
    rw [dif_pos i.isLt]
  have hfg : cutoff K N m = f.comp g := by
    apply LinearMap.ext
    intro x
    funext i
    change (if i.val < m then x i else 0) =
      (if h : i.val < m then x (Fin.castLE hm ⟨i.val,h⟩) else 0)
    split <;> rfl
  rw [hfg,rk,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hgf.surjective),
    LinearMap.finrank_range_of_inj hgf.injective,finrank_pi,Fintype.card_fin]

theorem factor_through [FiniteDimensional K W] (L : V →ₗ[K] W) (E : End K W)
    (hi : E*E = E) (hr : rk L = rk E) :
    ∃ A : End K W, ∃ B : V →ₗ[K] W, A.comp (E.comp B) = L := by
  let e := LinearEquiv.ofFinrankEq (LinearMap.range L) (LinearMap.range E) hr
  let B := (LinearMap.range E).subtype.comp (e.toLinearMap.comp L.rangeRestrict)
  let A := (LinearMap.range L).subtype.comp (e.symm.toLinearMap.comp E.rangeRestrict)
  have fix (x : LinearMap.range E) : E x.val = x.val := by
    obtain ⟨x,⟨y,rfl⟩⟩ := x
    exact congrArg (fun f : End K W => f y) hi
  refine ⟨A,B,?_⟩
  apply LinearMap.ext
  intro x
  have hfix : E (B x) = B x := fix (e (L.rangeRestrict x))
  have he : E.rangeRestrict (E (B x)) = e (L.rangeRestrict x) := by
    apply Subtype.ext
    change E (E (B x)) = B x
    rw [hfix,hfix]
  change (e.symm (E.rangeRestrict (E (B x)))).val = L x
  rw [he,e.symm_apply_apply]
  rfl

theorem block_factorization [Fintype σ] [Fintype τ] {N : ℕ}
    (M : σ → τ → End K (Fin N → K)) :
    ∃ (A : σ → σ → End K (Fin N → K))
      (B : σ → τ → End K (Fin N → K)) (m : σ → ℕ),
      (∀ i, m i ≤ N) ∧
      (∀ i j, M i j = ∑ r, A i r * (cutoff K N (m r) * B r j)) ∧
      ∑ i, rk (cutoff K N (m i)) = rk (blockOp M) := by
  let L := blockOp M
  have hsize : rk L ≤ (Finset.univ : Finset σ).card * N := by
    have h := rk_codomain L
    simpa [finrank_pi_fintype,finrank_pi] using h
  obtain ⟨m,hm,hs⟩ := allocate Finset.univ N _ hsize
  let E (i : σ) := cutoff K N (m i)
  have hsum : ∑ i, rk (E i) = rk L := by
    simpa only [E,fun i => cutoff_rank K (hm i)] using hs
  have hr : rk L = rk (diagonalOp E) := by rw [diagonal_rank,hsum]
  have hi : diagonalOp E * diagonalOp E = diagonalOp E := by
    apply LinearMap.ext
    intro x
    funext i
    exact congrArg (fun f : End K (Fin N → K) => f (x i)) (cutoff_square K N (m i))
  obtain ⟨A,B,h⟩ := factor_through L _ hi hr
  refine ⟨block A,block B,m,hm,?_,hsum⟩
  intro i j
  have he := block_factor (block A) E B i j
  rw [blockOp_block,h] at he
  unfold L at he
  rw [block_blockOp] at he
  exact he

end
end NCPoly
