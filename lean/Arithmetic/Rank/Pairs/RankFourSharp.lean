import Arithmetic.Rank.Pairs.RankFourFull

/-!
The bound d is attained over a single fixed finite field for every
d ≥ 2. The two frames are indistinguishable in either direction by
all complementary probes of smaller half-dimension.
-/
noncomputable section
namespace RankFour
open Matrix Module RankLoop
open scoped Matrix

variable {D K : Type} [Field K] [Fintype D] {M : Matrix D D K} (h : Transitive M)

theorem Transitive.negation (hm : Transitive M) (x : D → K) (hx : x ≠ 0) :
    ∃ k : ℕ, ∀ y, M.mulVec^[k] y = -y := by
  obtain ⟨k,hk⟩ := hm x hx (-x) (neg_ne_zero.mpr hx)
  have neg (m : ℕ) : M.mulVec^[m] (-x) = -(M.mulVec^[m] x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,mulVec_neg]
  refine ⟨k,fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy,neg_zero]
    exact Function.iterate_fixed M.mulVec_zero k
  obtain ⟨m,rfl⟩ := hm x hx y hy
  rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,hk,neg]

variable [DecidableEq D] [NeZero (2:K)]

theorem Transitive.no_hom (hm : Transitive M) (x : D → K) (hx : x ≠ 0) :
    finrank K (Hom (pair (M*M)) (pair M)) = 0 := by
  obtain ⟨k,hk⟩ := hm.negation x hx
  rw [Submodule.finrank_eq_zero]
  apply eq_bot_iff.mpr
  intro P hp
  change P = 0
  have he : P * (M*M) = M * P := hp 0
  have hh (n : ℕ) (v : D → K) :
      P *ᵥ M.mulVec^[2*n] v = M.mulVec^[n] (P *ᵥ v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,ih,Function.iterate_succ_apply]
      apply congrArg (M.mulVec^[n])
      change P *ᵥ M *ᵥ M *ᵥ v = M *ᵥ P *ᵥ v
      rw [mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,he]
  have hz (v : D → K) : P *ᵥ v = 0 := by
    have ht := hh k v
    rw [two_mul,Function.iterate_add_apply,hk,hk,neg_neg,hk] at ht
    have hh' : (2:K) • (P *ᵥ v) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp ht
    exact (smul_eq_zero.mp hh').resolve_left two_ne_zero
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact hz _

theorem Transitive.separates (hm : Transitive M) (hd : 1 < Fintype.card D) :
    d (frame M) (probes M) < d (frame (M*M)) (probes M) := by
  letI : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hp : finrank K (Hom (pair M) (pair M)) ≠ 0 := by
    rw [Ne,Submodule.finrank_eq_zero]
    intro h
    have hi : (1 : Matrix D D K) ∈ Hom (pair M) (pair M) := by intro i; simp
    rw [h,Submodule.mem_bot] at hi
    exact one_ne_zero hi
  have ha := defect M M
  have hb := defect (M*M) M
  have hv : (fun _ : D => (1 : K)) ≠ 0 := fun he => one_ne_zero (congrFun he (Classical.arbitrary D))
  rw [hm.no_hom _ hv] at hb
  omega

theorem sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) (ZMod 3),
      Complementary (frame A) ∧ Complementary (frame B) ∧
      (∀ (Y : Type) [Fintype Y] [DecidableEq Y], Fintype.card Y < n →
        ∀ T : Arrangement Y (ZMod 3), Complementary T → d (frame A) T = d (frame B) T) ∧
      ∃ T : Arrangement (Fin n) (ZMod 3), Complementary T ∧ d (frame A) T < d (frame B) T := by
  letI : NeZero (2 : ZMod 3) := ⟨by decide⟩
  obtain ⟨M,hM⟩ := singer n (by omega)
  have hd : 1 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have h₁ := orbit_position hM.simple hd
  have h₂ := orbit_position (hM.square hd) hd
  refine ⟨M,M*M,(frame_iff _).mpr h₁,(frame_iff _).mpr h₂,?_,
    probes M,(probes_iff _).mpr h₁,hM.separates hd⟩
  intro Y _ _ hy T ht
  rw [←Fintype.card_fin n] at hy
  exact (full hM.simple hy ht).trans (full (hM.square hd) hy ht).symm

end RankFour
