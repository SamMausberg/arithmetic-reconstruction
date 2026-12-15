import Arithmetic.Arrangements.Orbits.OrbitSim

/-! Two polynomial recoveries, from binary pairs and from signed
representations of the modular group. -/
noncomputable section
namespace Orbit.Recovery
open RankLoop Virtual

variable {D R S : Type} [CommRing R] [CommRing S] [Fintype D] [DecidableEq D]

theorem map_loop (f : R →+* S) (M : Pair D R) (i : Fin 3) :
    (RankLoop.pull M i).map f = RankLoop.pull (fun j => (M j).map f) i := by
  simp only [RankLoop.pull,←RingHom.mapMatrix_apply,map_mul,map_pow]

theorem map_mod (f : R →+* S) (M : Pair D R) (i : Fin 3) :
    (RankMod.pull M i).map f = RankMod.pull (fun j => (M j).map f) i := by
  have he : (fun j => (RankMod.unpack M j).map f) =
      RankMod.unpack (fun j => (M j).map f) := by
    funext j
    simp only [RankMod.unpack,RankMod.lead,←RingHom.mapMatrix_apply]
    split <;> simp only [map_mul,map_sub,map_pow,map_one]
  rw [RankMod.pull,RankMod.pull,Matrix.map_mul,map_loop,he]
  simp only [RankMod.lead,←RingHom.mapMatrix_apply,map_sub,map_mul,map_one,map_pow]

def loops : Recovery where
  pull := RankLoop.pull
  map := map_loop
  commute := RankLoop.pull_intertwine
  add := RankLoop.pull_direct
  power M k := RankLoop.pull_copies (T := Fin k) M

def group : Recovery where
  pull := RankMod.pull
  map := map_mod
  commute := RankMod.pull_intertwine
  add := RankMod.pull_direct
  power M k := RankMod.pull_copies (T := Fin k) M

end Orbit.Recovery
