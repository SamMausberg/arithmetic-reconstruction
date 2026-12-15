import Arithmetic.Rank.Pairs.RankTwistBinary
import Arithmetic.Rank.Pairs.RankTwistPrim

/-! Uniform binary coding, at fixed dimension expansion 300. -/
noncomputable section
namespace RankTwist
set_option synthInstance.maxSize 4096

theorem entry (n : ℕ) (S : RankHom.Support) (i : Fin 3)
    (p q : Tripled (Fin n) (Fin n)) :
    RankHom.decode (size n) (render n S) i (equiv n p) (equiv n q) =
      output (RankHom.decode n S) i p q := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (shapes (Fin n)).surjective p
  obtain ⟨⟨b,y⟩,rfl⟩ := (shapes (Fin n)).surjective q
  simp only [equiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (if (i.val,RankHom.Render.atPos (labels n) (a,x.val),
      RankHom.Render.atPos (labels n) (b,y.val)) ∈ render n S then 1 else 0) =
        output (RankHom.decode n S) i (fill a x) (fill b y)
  simp only [listed n S ((names n).mem (a,x)) ((names n).mem (b,y)),lookup]
  rcases output_binary n S i (fill a x) (fill b y) with h|h <;> simp [h]

theorem rendered (n : ℕ) (S : RankHom.Support) (i : Fin 3) :
    RankHom.decode (size n) (render n S) i =
      Matrix.reindex (equiv n) (equiv n) (output (RankHom.decode n S) i) := by
  ext p q
  simpa using entry n S i ((equiv n).symm p) ((equiv n).symm q)

theorem first (s : RankHom.Code) (i : Fin 3) :
    RankHom.first (compile s) i =
      Matrix.reindex (equiv s.1) (equiv s.1) (output (RankHom.first s) i) :=
  rendered _ _ _

theorem second (s : RankHom.Code) (i : Fin 3) :
    RankHom.second (compile s) i =
      Matrix.reindex (equiv s.1) (equiv s.1) (output (RankHom.second s) i) :=
  rendered _ _ _

theorem transfer (K : Type) [Field K] (s : RankHom.Code) :
    RankHom.Dominates K (compile s) ↔ RankHom.Dominates K s := by
  have h : RankHom.Dominates K (compile s) ↔
      RankHom.Order (RankHom.cast K (output (RankHom.first s)))
        (RankHom.cast K (output (RankHom.second s))) :=
    RankHom.move_order (Equiv.refl (Fin 3)) (equiv s.1)
      (fun t i j => congrArg (Int.castRingHom K) (entry _ _ _ _ _))
      (fun t i j => congrArg (Int.castRingHom K) (entry _ _ _ _ _))
  rw [h,output_cast,output_cast,output_order]
  rfl

end RankTwist
