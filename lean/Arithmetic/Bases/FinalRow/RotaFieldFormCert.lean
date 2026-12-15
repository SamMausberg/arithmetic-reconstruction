import Arithmetic.Bases.FinalRow.RotaFieldFormCoeff

/-! Explicit integer certificates. Each row has a scalar, a choice
    of cyclic versus split form, and a permutation acting on its
    coefficients. The kernel checks the resulting 50 integers. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5.Cert

private def p01234 : Perm := Equiv.ofBijective ![0,1,2,3,4] (by decide)
private def p01243 : Perm := Equiv.ofBijective ![0,1,2,4,3] (by decide)
private def p01423 : Perm := Equiv.ofBijective ![0,1,4,2,3] (by decide)
private def p02134 : Perm := Equiv.ofBijective ![0,2,1,3,4] (by decide)
private def p02143 : Perm := Equiv.ofBijective ![0,2,1,4,3] (by decide)
private def p02314 : Perm := Equiv.ofBijective ![0,2,3,1,4] (by decide)
private def p02341 : Perm := Equiv.ofBijective ![0,2,3,4,1] (by decide)
private def p02413 : Perm := Equiv.ofBijective ![0,2,4,1,3] (by decide)
private def p02431 : Perm := Equiv.ofBijective ![0,2,4,3,1] (by decide)
private def p04123 : Perm := Equiv.ofBijective ![0,4,1,2,3] (by decide)
private def p04213 : Perm := Equiv.ofBijective ![0,4,2,1,3] (by decide)
private def p04231 : Perm := Equiv.ofBijective ![0,4,2,3,1] (by decide)
private def p20134 : Perm := Equiv.ofBijective ![2,0,1,3,4] (by decide)
private def p20143 : Perm := Equiv.ofBijective ![2,0,1,4,3] (by decide)
private def p20314 : Perm := Equiv.ofBijective ![2,0,3,1,4] (by decide)
private def p20341 : Perm := Equiv.ofBijective ![2,0,3,4,1] (by decide)
private def p20413 : Perm := Equiv.ofBijective ![2,0,4,1,3] (by decide)
private def p23014 : Perm := Equiv.ofBijective ![2,3,0,1,4] (by decide)
private def p23041 : Perm := Equiv.ofBijective ![2,3,0,4,1] (by decide)
private def p23401 : Perm := Equiv.ofBijective ![2,3,4,0,1] (by decide)
private def p24013 : Perm := Equiv.ofBijective ![2,4,0,1,3] (by decide)
private def p01324 : Perm := Equiv.ofBijective ![0,1,3,2,4] (by decide)
private def p03124 : Perm := Equiv.ofBijective ![0,3,1,2,4] (by decide)
private def p03214 : Perm := Equiv.ofBijective ![0,3,2,1,4] (by decide)
private def p10234 : Perm := Equiv.ofBijective ![1,0,2,3,4] (by decide)
private def p40123 : Perm := Equiv.ofBijective ![4,0,1,2,3] (by decide)
private def p40213 : Perm := Equiv.ofBijective ![4,0,2,1,3] (by decide)
private def p40231 : Perm := Equiv.ofBijective ![4,0,2,3,1] (by decide)
private def p42013 : Perm := Equiv.ofBijective ![4,2,0,1,3] (by decide)
private def p01342 : Perm := Equiv.ofBijective ![0,1,3,4,2] (by decide)
private def p03142 : Perm := Equiv.ofBijective ![0,3,1,4,2] (by decide)

def off : List Item :=
  [ ⟨4,false,p01234⟩,
    ⟨-5,false,p01243⟩,
    ⟨3,false,p01423⟩,
    ⟨4,false,p02134⟩,
    ⟨-2,false,p02143⟩,
    ⟨-8,false,p02314⟩,
    ⟨7,false,p02341⟩,
    ⟨-4,false,p02413⟩,
    ⟨1,false,p02431⟩,
    ⟨-3,false,p04123⟩,
    ⟨-3,false,p04213⟩,
    ⟨3,false,p04231⟩,
    ⟨-8,false,p20134⟩,
    ⟨7,false,p20143⟩,
    ⟨4,false,p20314⟩,
    ⟨-2,false,p20341⟩,
    ⟨-3,false,p20413⟩,
    ⟨4,false,p23014⟩,
    ⟨-5,false,p23041⟩,
    ⟨3,false,p23401⟩,
    ⟨4,false,p24013⟩,
    ⟨3,true,p01234⟩,
    ⟨1,true,p01324⟩,
    ⟨-1,true,p02134⟩,
    ⟨-5,true,p02314⟩,
    ⟨4,true,p02341⟩,
    ⟨-1,true,p03124⟩,
    ⟨-1,true,p03214⟩,
    ⟨-2,true,p10234⟩ ]

def diag : List Item :=
  [ ⟨2,false,p01234⟩,
    ⟨-5,false,p01243⟩,
    ⟨7,false,p01423⟩,
    ⟨1,false,p02134⟩,
    ⟨5,false,p02143⟩,
    ⟨-3,false,p02314⟩,
    ⟨-3,false,p02413⟩,
    ⟨-4,false,p02431⟩,
    ⟨4,false,p04123⟩,
    ⟨1,false,p04213⟩,
    ⟨-1,false,p04231⟩,
    ⟨-3,false,p20134⟩,
    ⟨1,false,p20314⟩,
    ⟨5,false,p20341⟩,
    ⟨-7,false,p20413⟩,
    ⟨2,false,p23014⟩,
    ⟨-5,false,p23041⟩,
    ⟨7,false,p23401⟩,
    ⟨4,false,p24013⟩,
    ⟨-2,false,p40123⟩,
    ⟨-2,false,p40213⟩,
    ⟨2,false,p40231⟩,
    ⟨4,false,p42013⟩,
    ⟨3,true,p01234⟩,
    ⟨3,true,p01324⟩,
    ⟨6,true,p01342⟩,
    ⟨-3,true,p02134⟩,
    ⟨-6,true,p02314⟩,
    ⟨-3,true,p02341⟩,
    ⟨6,true,p03124⟩,
    ⟨3,true,p03142⟩,
    ⟨3,true,p03214⟩ ]

def offTarget : Coeff := fun b i j ↦ if b = true ∧ i = 0 ∧ j = 1 then 32 else 0

def diagTarget : Coeff := fun b i j ↦ if b = false ∧ i < 2 ∧ j < 2 then
  (if i = j then 32 else -32) else 0

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

lemma check_off : coeffs off = offTarget := by
  funext b i j
  revert b i j
  decide +kernel

lemma check_diag : coeffs diag = diagTarget := by
  funext b i j
  revert b i j
  decide +kernel

end Rota.Field5.Cert
