import Arithmetic.Rank.Orientation.RigCalibration
import Arithmetic.Rank.Bounds.RankCorrection

/-!
# The two coordinates of an approximate square

After compression to two groups, measure every error by the rank of a
difference. The parity relation and three approximate involutions then
give a single invertible map, valid for all the selector columns at once.
Here d bounds the errors after compression in Lemma 112.1.
-/

namespace RankGap.Transfer.Square

open Module

variable {K V W T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]
  [FiniteDimensional K V] [FiniteDimensional K W] {d : ℕ}

/-- Marginals of two contexts coincide up to the sum of the two deficits. -/
theorem marginals {A B S T : End K W} (hS : Near S 1 d) (hT : Near T 1 d)
    (hA : A*(T-B) = 0) (hB : (S-A)*B = 0) : Near A B (2*d) := by
  rw [mul_sub, sub_eq_zero] at hA
  rw [sub_mul, sub_eq_zero] at hB
  have f := hT.symm.left A
  have g := hS.right B
  rw [mul_one, hA] at f
  rw [one_mul, hB] at g
  exact (f.trans g).mono (by omega)

/-- Cancel the outer letters of the two products for the last cell. -/
theorem parity {U P X Q D : End K W}
    (hU : Near (U*U) 1 d) (hQ : Near (Q*Q) 1 d)
    (hP : Near P D d)
    (h : Near (U*P*(X*Q)) (-(U*X*(P*Q))) d) :
    Near (D*X) (-(X*D)) (7*d) := by
  have cancel (L M : End K W) : Near (U*(U*L*(M*Q))*Q) (L*M) (2*d) := by
    have v := (hU.right (L*M)).mul hQ
    rw [one_mul, mul_one] at v
    simp only [mul_assoc] at v ⊢
    exact v.mono (by omega)
  have r := (h.left U).right Q
  rw [mul_neg,neg_mul] at r
  have f := (hP.symm.right X).trans (cancel P X).symm
  have g := ((cancel X P).trans (hP.left X)).neg
  exact ((f.trans r).trans g).mono (by omega)

private theorem small {A : End K V} (two : (2 : K) ≠ 0) (h : Near A (-A) d) :
    Near A 0 d := by
  apply Near.of_zero
  apply le_trans _ h.bound
  apply rk_ker_mono
  intro v hv
  have eq : A v + A v = 0 := by
    simpa only [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.neg_apply,
      sub_neg_eq_add] using hv
  rw [LinearMap.mem_ker]
  have f : (2 : K) • A v = 0 := by rw [two_smul,eq]
  exact (smul_eq_zero.mp f).resolve_left two

omit [FiniteDimensional K V] [FiniteDimensional K W] in
private theorem one_corner (a : Vertex K V W) : corner a a 1 = 1 := by
  simpa only [mul_one,corner_self] using (corner_left a a 1).symm

private theorem diagonal (two : (2 : K) ≠ 0) (a b : Vertex K V W)
    (split : a.P+b.P=1) {X : End K W}
    (h : Near ((a.P-b.P)*X) (-(X*(a.P-b.P))) d) :
    Near (corner a a X) 0 d := by
  have ea := congrArg (corner a a) (congrArg (fun Z : End K W => Z*X) split)
  have eb := congrArg (corner a a) (congrArg (fun Z : End K W => X*Z) split)
  simp only [add_mul, one_mul, corner_add, corner_left, add_eq_left] at ea
  simp only [mul_add, mul_one, corner_add, corner_right, add_eq_left] at eb
  have f := corner_near a a h
  rw [sub_mul,mul_sub,corner_neg,corner_sub,corner_sub,corner_left,corner_right,
      ea,eb,sub_zero] at f
  exact small two f

theorem corrected_blocks (two : (2 : K) ≠ 0) (a b : Vertex K V W)
    (split : a.P+b.P=1) {U P X Q : End K W}
    (hU : Near (U*U) 1 d) (hQ : Near (Q*Q) 1 d) (hX : Near (X*X) 1 d)
    (hP : Near P (a.P-b.P) d)
    (h : Near (U*P*(X*Q)) (-(U*X*(P*Q))) d) :
    ∃ e : V ≃ₗ[K] V, Near (corner a a X) 0 (7*d) ∧ Near (corner b b X) 0 (7*d) ∧
      Near (corner b a X) e.toLinearMap (8*d) ∧
      Near (corner a b X) e.symm.toLinearMap (16*d) := by
  have anti := parity hU hQ hP h
  have aa := diagonal two a b split anti
  have bb : Near (corner b b X) 0 (7*d) := by
    apply diagonal two b a ((add_comm _ _).trans split)
    rw [← neg_sub,neg_mul,mul_neg]
    exact anti.neg
  have f := corner_near a a hX
  rw [one_corner,show X*X=X*(a.P+b.P)*X by rw [split,mul_one],mul_add,add_mul,
    corner_add,corner_mul,corner_mul] at f
  have g := aa.right (corner a a X)
  rw [zero_mul] at g
  have nearInv : Near (corner a b X * corner b a X) 1 (8*d) := by
    have v := f.sub g
    rw [add_sub_cancel_left,sub_zero] at v
    exact v.mono (by omega)
  obtain ⟨e,he⟩ := correct_left_inverse _ _ nearInv
  refine ⟨e,aa,bb,he,?_⟩
  have val := ((he.symm.left (corner a b X)).trans nearInv).right
    (e.symm.toLinearMap : End K V)
  have id : e.toLinearMap * e.symm.toLinearMap = (1 : End K V) := by
    ext v
    exact e.apply_symm_apply v
  rw [mul_assoc,id,mul_one,one_mul] at val
  exact val.mono (by omega)

/-- The same e works on every column space, for either choice of sign. -/
theorem selector (a b : Vertex K V W) (split : a.P+b.P=1) {X : End K W}
    (bb : Near (corner b b X) 0 (7*d)) {e : V ≃ₗ[K] V}
    (he : Near (corner b a X) e.toLinearMap (8*d))
    {Z Y : T →ₗ[K] W} (h : Near (X ∘ₗ Z) Y d) :
    Near (e.toLinearMap ∘ₗ a.L ∘ₗ Z) (b.L ∘ₗ Y) (16*d) := by
  have v := (he.symm.pre (a.L ∘ₗ Z)).add (bb.symm.pre (b.L ∘ₗ Z))
  rw [LinearMap.zero_comp,add_zero] at v
  have s : corner b a X ∘ₗ (a.L ∘ₗ Z) + corner b b X ∘ₗ (b.L ∘ₗ Z) =
      b.L ∘ₗ (X ∘ₗ Z) := by
    change b.L ∘ₗ ((X*a.P) ∘ₗ Z) + b.L ∘ₗ ((X*b.P) ∘ₗ Z) = _
    rw [← LinearMap.comp_add,← LinearMap.add_comp,← mul_add,split,mul_one]
  rw [s] at v
  exact (v.trans (h.post b.L)).mono (by omega)

end RankGap.Transfer.Square
