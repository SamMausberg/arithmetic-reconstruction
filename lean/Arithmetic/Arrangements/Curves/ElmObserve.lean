import Arithmetic.Arrangements.Curves.ElmProbe

/-! The measurements at a marked point have two coordinates.
Their equations distinguish opposite points even on nonsemisimple probes. -/
noncomputable section
namespace Elm
open Orbit Module
variable {K : Type} [Field K] [Cubic K] (p : Dot K)
  {L V : Type} [CommRing L] [Algebra K L] [AddCommGroup V] [Module K V]
  [Module (R K) V] [IsScalarTower K (R K) V]
  [Module L V] [IsScalarTower K L V] [SMulCommClass (R K) L V]

def a {d : ℕ} (hd : 3 ≤ d) : (twist p d).L := ⟨horiz p.x,(pointed_iff ..).mpr
  ⟨by rw [pole_horiz]; exact_mod_cast (show _ ≤ d+1 by omega),(vanishes ..).mpr (belongs p).1⟩⟩
def b {d : ℕ} (hd : 3 ≤ d) : (twist p d).L := ⟨vert p.y,(pointed_iff ..).mpr
  ⟨by rw [pole_vert]; exact_mod_cast (show _ ≤ d+1 by omega),(vanishes ..).mpr (belongs p).2⟩⟩
def xa {d : ℕ} (hd : 3 ≤ d) : (twist p d).L := ⟨X₀ K * horiz p.x,(pointed_iff ..).mpr
  ⟨by rw [pole_mul,pole_x,pole_horiz]; exact_mod_cast (show _ ≤ d+1 by omega),
    by rw [map_mul,(vanishes ..).mpr (belongs p).1,mul_zero]⟩⟩

variable {d : ℕ} (hd : 3 ≤ d)

def observe : Measurements (twist p d) L V →ₗ[L] V × V where
  toFun m := (m.val.1 (a p hd),m.val.1 (b p hd))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower K (R K) V] in
theorem observe_injective : Function.Injective (observe (L:=L) (V:=V) p hd) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m h
  exact detect m (pointed_into _ p (by omega : 1 ≤ d) (closed m)
    (null_contains m (a p hd) (congrArg Prod.fst h)) (null_contains m (b p hd) (congrArg Prod.snd h)))

def disk (x : K) : R K := X₀ K ^ 2 + c x * X₀ K + c (x^2+c₁ K)

variable (m : Measurements (twist p d) L V)
theorem relation₁ :
    vert p.y • (observe p hd m).1 = horiz p.x • (observe p hd m).2 := by
  let Z := twist p d
  have e : shift Z 2 (a p hd) - p.y • includeAt Z (a p hd) =
      shift Z 1 (b p hd) - p.x • includeAt Z (b p hd) := by
    apply Subtype.ext
    change Y₀ K * horiz p.x - p.y • horiz p.x = X₀ K * vert p.y - p.x • vert p.y
    rw [horiz,vert,Algebra.smul_def,Algebra.smul_def,c,c]
    ring
  have h := congrArg m.val.2 e
  rw [map_sub,map_sub,read,read,map_smul,map_smul,identity,identity,v1,v2] at h
  rw [vert,horiz,sub_smul,sub_smul,c,c,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
  exact h

theorem relation₂ :
    (Y₀ K + c p.y) • (observe p hd m).2 = disk p.x • (observe p hd m).1 := by
  let Z := twist p d
  have e : shift Z 2 (b p hd) + p.y • includeAt Z (b p hd) =
      shift Z 1 (xa p hd) + p.x • shift Z 1 (a p hd) + (p.x^2+c₁ K) • includeAt Z (a p hd) := by
    apply Subtype.ext
    change Y₀ K * vert p.y + p.y • vert p.y =
      X₀ K * (X₀ K * horiz p.x) + p.x • (X₀ K * horiz p.x) + (p.x^2+c₁ K) • horiz p.x
    simp only [horiz,vert,Algebra.smul_def,c,map_pow,map_add]
    have h := congrArg (algebraMap K (R K)) p.h
    rw [map_pow,map_add,map_add,map_pow,map_mul] at h
    linear_combination curve K - h
  have he : m.val.1 (xa p hd) = X₀ K • m.val.1 (a p hd) := by
    rw [← identity m (xa p hd)]
    exact read m 1 (a p hd)
  have h := congrArg m.val.2 e
  simp only [map_add,map_smul] at h
  rw [read,identity,read,read,identity,v1,v2,he] at h
  rw [add_smul (p.x^2), pow_two p.x,mul_smul] at h
  simp only [disk,c,add_smul,mul_smul,IsScalarTower.algebraMap_smul,pow_two]
  exact h

end Elm
