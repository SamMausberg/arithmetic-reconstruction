import Arithmetic.Arrangements.Curves.ElmDiagram

/-! The explicit quiver representations have arrows 1, x and y. -/
noncomputable section
namespace Elm
open Module Orbit

variable {K : Type} [Field K] [Cubic K]
def var (K : Type) [Field K] [Cubic K] (i : Fin 3) : R K :=
  if i = 0 then 1 else if i = 1 then X₀ K else Y₀ K

@[simp] theorem v0 (K : Type) [Field K] [Cubic K] : var K 0 = 1 := rfl
@[simp] theorem v1 (K : Type) [Field K] [Cubic K] : var K 1 = X₀ K := rfl
@[simp] theorem v2 (K : Type) [Field K] [Cubic K] : var K 2 = Y₀ K := rfl

theorem weight (K : Type) [Field K] [Cubic K] (i : Fin 3) : pole (var K i) ≤ 3 := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [v0,pole_one]; norm_num
  · rw [v1,pole_x]; norm_num
  · rw [v2,pole_y]

theorem advance (K : Type) [Field K] [Cubic K] (i : Fin 3) (d : ℕ) (a : R K) (ha : pole a ≤ d) :
    pole (var K i * a) ≤ ↑(d+3) := by
  rw [pole_mul,Nat.cast_add,add_comm (pole _)]
  exact add_le_add ha (weight K i)

structure Spaces (K : Type) [Field K] [Cubic K] where
  L : Submodule K (R K)
  H : Submodule K (R K)
  [fl : Module.Finite K L]
  [fh : Module.Finite K H]
  carries : ∀ i, ∀ x ∈ L, var K i * x ∈ H
attribute [instance] Spaces.fl Spaces.fh

def free (K : Type) [Field K] [Cubic K] (d : ℕ) : Spaces K where
  L := plain K d
  H := plain K (d+3)
  carries i a ha := advance K i d a ha

def twist (p : Dot K) (d : ℕ) : Spaces K where
  L := pointed p d
  H := pointed p (d+3)
  carries i a ha := by
    obtain ⟨h,h'⟩ := (pointed_iff _ _ _).mp ha
    exact (pointed_iff _ _ _).mpr
      ⟨by rw [show d+3+1=d+1+3 by omega]; exact advance K i _ a h,by rw [map_mul,h',mul_zero]⟩

def shift (S : Spaces K) (i : Fin 3) : S.L →ₗ[K] S.H where
  toFun w := ⟨_,S.carries i _ w.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

def rep (S : Spaces K) : Rep K where
  S := S.L
  T := S.H
  arrow := shift S

abbrev M (K : Type) [Field K] [Cubic K] (d : ℕ) := rep (free K d)
abbrev N (p : Dot K) (d : ℕ) := rep (twist p d)

variable {D : Rules K} {L P Q H : Spaces K}
  (s : Valid D L.L P.L Q.L H.L) (t : Valid D L.H P.H Q.H H.H)

theorem entry_in (i : Fin 3) (x : L.L) : t.put (shift L i x) =
    ((shift P i).prodMap (shift Q i)) (s.put x) := by
  apply Prod.ext
  · exact Subtype.ext (mul_left_comm _ _ _)
  · apply Subtype.ext
    apply mul_left_cancel₀ D.hd
    change D.d * (t.aux _).val = D.d * (var K i * (s.aux x).val)
    rw [t.d_aux,mul_left_comm D.d,s.d_aux]
    exact mul_left_comm _ _ _

theorem entry_out (i : Fin 3) (x : P.L × Q.L) :
    t.get (((shift P i).prodMap (shift Q i)) x) = shift H i (s.get x) := by
  apply Subtype.ext
  apply mul_left_cancel₀ D.hg
  change D.g * (t.image _).val = D.g * (var K i * (s.image x).val)
  rw [t.g_image,mul_left_comm D.g,s.g_image]
  change D.e*(var K i * x.1.val)+D.f*(var K i * x.2.val) = _
  ring

def exactSequence
    (source : finrank K P.L + finrank K Q.L = finrank K L.L + finrank K H.L)
    (target : finrank K P.H + finrank K Q.H = finrank K L.H + finrank K H.H) :
    Extn (rep L) ((rep P).both (rep Q)) (rep H) where
  s := s.put
  t := t.put
  j := s.get
  p := t.get
  source := s.short source
  target := t.short target
  left := entry_in s t
  right := entry_out s t

end Elm
