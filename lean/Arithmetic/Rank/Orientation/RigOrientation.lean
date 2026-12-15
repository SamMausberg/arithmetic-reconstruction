import Arithmetic.Rank.Orientation.RigGlobal
import Arithmetic.Rank.Orientation.RigCorners

/-!
The oriented frame theorem. All constants are absolute, independent of
the field, the number of axes, and the block size. The proof gives 33876
times the private excess for each R or C idempotent. The public interface
rounds this upward so that intermediate estimates can be changed freely.
-/

namespace RankGap.Transfer.SlotFit

open Module Label Vertex

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ} (F : SlotFit I K V W)
  [Fintype I] [FiniteDimensional K V] [FiniteDimensional K W] [Nontrivial I]
  (hd : finrank K W = Fintype.card (Option I) * finrank K V + d)

theorem aux_pair (i j : I) :
    Near (F.X hd none (some i)) (F.X hd none (some j)) (5378*d) := by
  by_cases ij : i = j
  · subst j; exact (Near.refl _).mono (Nat.zero_le _)
  let T := F.window hd i j ij
  have m := twist_near (T.pick 2) T.auxiliary_X
  exact (((F.first_aux hd ij).symm.trans m).trans (F.second_aux hd ij)).mono (by omega)

theorem aux_square (i : I) :
    Near (F.X hd none (some i) * F.X hd none (some i)) (F.X hd none (some i)) (6462*d) := by
  obtain ⟨j,ji⟩ := exists_ne i
  let T := F.window hd i j (Ne.symm ji)
  have n := F.first_aux hd (Ne.symm ji)
  have m := twist_near (T.pick 2) T.auxiliary_square
  rw [twist_mul] at m
  exact (((n.symm.mul n.symm).trans m).trans n).mono (by omega)

theorem choose_projection :
    ∃ p : End K V, p*p = p ∧ ∀ i, Near (F.X hd none (some i)) p (11840*d) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨p,hp,near⟩ := correct_projection (F.X hd none (some i))
  refine ⟨p,hp,fun j => ?_⟩
  exact ((F.aux_pair hd j i).trans (near.mono (F.aux_square hd i).bound)).mono (by omega)

variable {p : End K V} (h : ∀ i, Near (F.X hd none (some i)) p (11840*d))

include h

theorem estimate_X {i j : I} (ij : i ≠ j) :
    Near (F.X hd (some i) (some j)) p (16206*d) := by
  let T := F.window hd i j ij
  have m := twist_near (T.pick 2) T.data_X
  have n := (F.first_aux hd ij).trans (h i)
  exact (((F.match_X hd ij).symm.trans m).trans n).mono (by omega)

theorem estimate_Y {i j : I} (ij : i ≠ j) :
    Near (F.Y hd (some i) (some j)) (1-p) (17630*d) := by
  let T := F.window hd i j ij
  have m := twist_near (T.pick 2) T.data_Y
  rw [twist_sub,twist_one] at m
  have n := (Near.refl (1 : End K V)).sub ((F.first_aux hd ij).trans (h i))
  exact (((F.match_Y hd ij).symm.trans m).trans n).mono (by omega)

theorem estimate_D {i j : I} (ij : i ≠ j) :
    Near (F.D (some i) (some j))
      (cross (F.axes hd (some i)) (F.axes hd (some j)) p (1-p)) (33874*d) := by
  let T := F.window hd i j ij
  have reconstruct : Near (F.D (some i) (some j))
      (cross (F.axes hd (some i)) (F.axes hd (some j))
        (F.X hd (some i) (some j)) (F.Y hd (some i) (some j))) (38*d) :=
    T.D_reconstruct (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
      (F.axes_agree hd (some i)) (F.axes_agree hd (some j))
  have m := cross_near (F.axes hd (some i)) (F.axes hd (some j))
    (F.estimate_X hd h ij) (F.estimate_Y hd h ij)
  exact (reconstruct.trans m).mono (by omega)

theorem estimate_R {i j : I} (ij : i ≠ j) :
    Near (F.R (some i) (some j)).P (modelR (F.axes hd) p i j) (33874*d) := by
  have e := (Near.refl (F.anchor (some i)).P).add (F.estimate_D hd h ij)
  rw [D,add_sub_cancel,zero_add] at e
  rw [modelR,add_assoc,F.axes_agree]
  exact e

theorem estimate_C {i j : I} (ij : i ≠ j) :
    Near (F.C (some i) (some j)).P (modelC (F.axes hd) p i j) (33876*d) := by
  let T := F.window hd i j ij
  have n : Near (F.C (some i) (some j)).P
      ((F.anchor (some i)).P - F.D (some j) (some i)) (2*d) :=
    T.getC (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide)
  have e := (Near.refl (F.anchor (some i)).P).sub (F.estimate_D hd h (Ne.symm ij))
  rw [modelC,sub_sub,F.axes_agree]
  exact (n.trans e).mono (by omega)

omit h in
include hd in
/-- Any fitting of the oriented frame graph admits a single coordinate
system and a single projection describing all its data-axis R and C labels. -/
theorem orient : Nonempty (Oriented F d) := by
  obtain ⟨p,pid,hp⟩ := F.choose_projection hd
  exact ⟨{
    axis := F.axes hd
    agree := F.axes_agree hd
    off := F.axes_off hd
    p := p
    pid := pid
    Rnear := fun _ _ ij => (F.estimate_R hd hp ij).mono (by unfold orientationCost; omega)
    Cnear := fun _ _ ij => (F.estimate_C hd hp ij).mono (by unfold orientationCost; omega)
  }⟩

end RankGap.Transfer.SlotFit
