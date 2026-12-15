import Arithmetic.Rank.Orientation.RigTransport

/-!
Global coordinates. In every window the noisy local change of coordinates
is within rank 412d of a block of the two shared R labels. Choose a true
isomorphism per axis and use it for every window, at cost at most 824d.
-/

namespace RankGap.Transfer.SlotFit

open Module Label Vertex

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ} (F : SlotFit I K V W)

def D (i j : Option I) := (F.R i j).P - (F.anchor i).P

def marker (i : I) :=
  corner (F.anchor none) (F.anchor (some i)) (F.D none (some i) - F.D (some i) none)

variable [Fintype I] [FiniteDimensional K V] [FiniteDimensional K W]
  (hd : finrank K W = Fintype.card (Option I) * finrank K V + d)

theorem read_first {i j : I} (ij : i ≠ j) :
    Near ((F.window hd i j ij).ident 0).toLinearMap (F.marker i) (412*d) :=
  (F.window hd i j ij).ident_read (i:=0) (by decide)

theorem read_second {i j : I} (ij : i ≠ j) :
    Near ((F.window hd i j ij).ident 1).toLinearMap (F.marker j) (412*d) :=
  (F.window hd i j ij).ident_read (i:=1) (by decide)

variable [Nontrivial I]

include hd in
theorem choose_ident (i : I) :
    ∃ f : V ≃ₗ[K] V, Near f.toLinearMap (F.marker i) (412*d) := by
  obtain ⟨j,h⟩ := exists_ne i
  exact ⟨_,F.read_first hd (Ne.symm h)⟩

noncomputable def ident : Option I → V ≃ₗ[K] V
  | none => LinearEquiv.refl K V
  | some i => (F.choose_ident hd i).choose

theorem id_first {i j : I} (ij : i ≠ j) :
    Near ((F.window hd i j ij).ident 0).toLinearMap
      (F.ident hd (some i)).toLinearMap (824*d) := by
  have h : Near (F.ident hd (some i)).toLinearMap (F.marker i) (412*d) :=
    (F.choose_ident hd i).choose_spec
  exact ((F.read_first hd ij).trans h.symm).mono (by omega)

theorem id_second {i j : I} (ij : i ≠ j) :
    Near ((F.window hd i j ij).ident 1).toLinearMap
      (F.ident hd (some j)).toLinearMap (824*d) := by
  have h : Near (F.ident hd (some j)).toLinearMap (F.marker j) (412*d) :=
    (F.choose_ident hd j).choose_spec
  exact ((F.read_second hd ij).trans h.symm).mono (by omega)

theorem id_aux {i j : I} (ij : i ≠ j) :
    Near ((F.window hd i j ij).ident 2).toLinearMap
      (F.ident hd none).toLinearMap (824*d) := by
  rw [Window.ident_two]
  exact (Near.refl _).mono (Nat.zero_le _)

noncomputable def axes (i : Option I) := (F.anchor i).move (F.ident hd i).symm

theorem axes_agree (i : Option I) : (F.axes hd i).P = (F.anchor i).P := move_P _ _

theorem axes_off (i j : Option I) (ij : i ≠ j) :
    (F.axes hd i).forbids (F.axes hd j) := by
  intro v
  change (F.ident hd i).symm.symm
    ((F.anchor i).L ((F.anchor j).Q ((F.ident hd j).symm v))) = 0
  rw [F.off i j ij,map_zero]

noncomputable def X (i j : Option I) := corner (F.axes hd i) (F.axes hd j) (F.D i j)

noncomputable def Y (i j : Option I) := corner (F.axes hd j) (F.axes hd i) (F.D i j)

theorem first_aux {i j : I} (ij : i ≠ j) :
    let T := F.window hd i j ij
    Near (twist (T.pick 2) (T.X 2 0)) (F.X hd none (some i)) (1648*d) := by
  let T := F.window hd i j ij
  exact T.twist_match 2 0 (T.D 2 0) (F.id_aux hd ij) (F.id_first hd ij)

theorem second_aux {i j : I} (ij : i ≠ j) :
    let T := F.window hd i j ij
    Near (twist (T.pick 2) (T.X 2 1)) (F.X hd none (some j)) (1648*d) := by
  let T := F.window hd i j ij
  exact T.twist_match 2 1 (T.D 2 1) (F.id_aux hd ij) (F.id_second hd ij)

theorem match_X {i j : I} (ij : i ≠ j) :
    let T := F.window hd i j ij
    Near (twist (T.pick 2) (T.X 0 1)) (F.X hd (some i) (some j)) (1648*d) := by
  let T := F.window hd i j ij
  exact T.twist_match 0 1 (T.D 0 1) (F.id_first hd ij) (F.id_second hd ij)

theorem match_Y {i j : I} (ij : i ≠ j) :
    let T := F.window hd i j ij
    Near (twist (T.pick 2) (T.Y 0 1)) (F.Y hd (some i) (some j)) (1648*d) := by
  let T := F.window hd i j ij
  exact T.twist_match 1 0 (T.D 0 1) (F.id_second hd ij) (F.id_first hd ij)

end RankGap.Transfer.SlotFit
