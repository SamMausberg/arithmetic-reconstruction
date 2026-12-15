import Arithmetic.Arrangements.Orbits.OrbitCorner

/-!
All matrix polynomial rank inequalities can hold without a single
virtual geometric degeneration, on any positive multiple. The same
two pairs work over every field, including with the modular relations.
-/
noncomputable section
namespace Orbit
open Virtual RankLoop

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {s : RankHom.Code}

theorem stable_of {M N : Pair D K} (F : Recovery) {z : Cls K}
    (hm : cl (matrixRep (F.pull M)) = cl (matrixRep (coeff K s.1 s.2.1)) + z)
    (hn : cl (matrixRep (F.pull N)) = cl (matrixRep (coeff K s.1 s.2.2)) + z)
    (h : StableSim M N) : Stable K s := by
  obtain ⟨n,hp,hg⟩ := geometric_pre (F.geometric h)
  rw [hm,hn,smul_add,smul_add] at hg
  exact realize hp hg.cancel

def Gap (M N : Pair D K) : Prop :=
  RankLoop.Order M N ∧ Words.Tests M N ∧ ¬StableSim M N

theorem both (h : RankHom.Dominates K s) (v : ¬Stable K s) :
    let A := RankHom.cast K (RankHom.first s)
    let B := RankHom.cast K (RankHom.second s)
    Gap (embed A) (embed B) ∧
    Gap (RankMod.encode (embed A)) (RankMod.encode (embed B)) := by
  intro A B
  have ha : coeff K s.1 s.2.1 = A := coeff_cast K _ _
  have hb : coeff K s.1 s.2.2 = B := coeff_cast K _ _
  have ho := (RankLoop.order A B).mpr h
  have hh := (RankMod.order _ _ (RankMod.unit_embed A) (RankMod.unit_embed B)).mpr ho
  refine ⟨⟨ho,Words.monotone ho,?_⟩,⟨hh,Words.monotone hh,?_⟩⟩
  · obtain ⟨z,hz⟩ := inactive K (Fin s.1) (Fin s.1)
    intro g
    exact v (stable_of (z := z) Recovery.loops (by rw [ha]; exact hz _)
      (by rw [hb]; exact hz _) g)
  · obtain ⟨z,hz⟩ := inactive_group K (Fin s.1) (Fin s.1)
    intro g
    exact v (stable_of (z := z) Recovery.group (by rw [ha]; exact hz _)
      (by rw [hb]; exact hz _) g)

def UniversalGap (M N : Pair D ℤ) := ∀ (K : Type) [Field K],
  Gap (RankHom.cast K M) (RankHom.cast K N)

def Binary (M : Pair D ℤ) := ∀ i j k, M i j k = 0 ∨ M i j k = 1
def Signed (M : Pair D ℤ) := ∀ i j k, M i j k = -1 ∨ M i j k = 0 ∨ M i j k = 1

theorem pairs :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M N : Pair D ℤ),
      Binary M ∧ Binary N ∧ UniversalGap M N ∧
      Signed (RankMod.encode M) ∧ Signed (RankMod.encode N) ∧
      RankMod.Modular (RankMod.encode M) ∧ RankMod.Modular (RankMod.encode N) ∧
      UniversalGap (RankMod.encode M) (RankMod.encode N) := by
  obtain ⟨s,ho,_,hv⟩ := Virtual.all_fields.{0,0}
  refine ⟨Slots (Fin s.1) (Fin s.1),inferInstance,inferInstance,
    embed (RankHom.first s),embed (RankHom.second s),binary _ _,binary _ _,?_,
    RankMod.signed _ _,RankMod.signed _ _,RankMod.modular _,RankMod.modular _,?_⟩
  · intro L _
    rw [cast_embed,cast_embed]
    exact (both (ho L) (hv L)).1
  · intro L _
    rw [RankMod.cast_all,RankMod.cast_all]
    exact (both (ho L) (hv L)).2

end Orbit
