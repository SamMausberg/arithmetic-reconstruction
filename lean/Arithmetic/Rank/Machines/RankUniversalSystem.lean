import Arithmetic.Rank.Machines.RankUniversalMachine

/-!
A register program is represented by a fixed list of polynomial equations.
Packing and reading are one-sided. The weighted identity for U sends
the auxiliary label back one level without any division. This is the key
to exact finite models over every field.
-/
namespace RankUniversal
open Module LinearMap RankClock
noncomputable section

variable {ι : Type*}

structure System (p : Machine ι) (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  G : Submodule K W
  Z : End K W
  Z' : End K W
  A : End K W
  P : End K W
  H : End K W
  Y : End K W
  F : End K W
  V : End K W
  S : W × W →ₗ[K] W
  S' : W →ₗ[K] W × W
  U : W × W →ₗ[K] W
  J : W →ₗ[K] W × W
  X : ι → End K W
  B : ι → End K W
  C : ι → End K W
  D : End K W
  L : End K W
  T : End K W
  R : End K (W × W)
  M : End K (W × W)
  inv : ∀ x ∈ G, Z' (Z x) = x
  weightInv : ∀ x ∈ G, V (F x) = A x
  kill : ∀ x ∈ G, P (V (H x - x)) = 0
  detect : ∀ x ∈ G, Y (H x - x) = A x - P x
  start : ∀ x ∈ G, ∀ y ∈ G, S' (S (x,y)) = (P x,P y)
  undo : ∀ x ∈ G, ∀ y ∈ G, J (U (x,y)) = (A x-P x,A y-P y)
  active : ∀ x ∈ G, ∀ y ∈ G, A (U (x,y)) = U (x,y)
  clock : ∀ x ∈ G, ∀ y ∈ G, H (U (x,y)) = U (Z' (H x),Z' (H y))
  weightClock : ∀ x ∈ G, ∀ y ∈ G, U (x,y) = F (U (V (H x-x),V (H y-y)))
  init : ∀ i, ∀ x ∈ G, X i (P x) = P x
  test : ∀ i, ∀ x ∈ G, B i (V (X i x - x)) = 0
  test' : ∀ i, ∀ x ∈ G, C i (X i x - x) = x - B i x
  step : ∀ i, ∀ x ∈ G, (RankUniversal.twice (X i)) (J x) =
    J (Rule.op Z Z' H X B (p.update i) x)
  readUndo : ∀ x ∈ G, ∀ y ∈ G, M (R (x,y)) = (D x,D y)
  readA : ∀ x ∈ G, ∀ y ∈ G, A (R (x,y)).1 = (R (x,y)).1
  readFirst : ∀ x ∈ G, ∀ y ∈ G, B p.first (R (x,y)).1 = (R (x,y)).1
  readSecond : ∀ x ∈ G, ∀ y ∈ G, B p.second (R (x,y)).1 = (R (x,y)).1
  readD : ∀ x ∈ G, ∀ y ∈ G, D (R (x,y)).2 = (R (x,y)).2
  readClock : ∀ x ∈ G, ∀ y ∈ G,
    (H (R (x,y)).1,L (R (x,y)).2) = ((R (L x,L y)).1,Z (R (L x,L y)).2)
  readWeight : ∀ x ∈ G, ∀ y ∈ G,
    (F (R (x,y)).1,T (R (x,y)).2) =
      ((R (T x,T y)).1,(R (T (Z (L x)-x),T (Z (L y)-y))).2)
  commP : ∀ x ∈ G, P (V (Z x)) = Z (P (V x))
  commB : ∀ i, ∀ x ∈ G, B i (V (Z x)) = Z (B i (V x))
  commU : ∀ x ∈ G, ∀ y ∈ G, U (Z x,Z y) = Z (U (x,y))
  commF : ∀ x ∈ G, ∀ y ∈ G, F (U (V (Z x),V (Z y))) = Z (F (U (V x,V y)))
  commJ : ∀ x ∈ G, J (Z x) = RankUniversal.twice Z (J x)
  commT : ∀ x ∈ G, T (Z x) = Z (T x)
  commR : ∀ x ∈ G, ∀ y ∈ G, R (Z x,Z y) = RankUniversal.twice Z (R (x,y))

def agree {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (X Y : End K W) :
    Submodule K W := ker (X-Y)

@[simp] theorem mem_agree {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {X Y : End K W} {x : W} : x ∈ agree X Y ↔ X x = Y x := by
  simp [agree,sub_eq_zero]

namespace System
variable {p : Machine ι} {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (s : System p K W)

def level (j : ℕ) : Submodule K W :=
  fixed s.A ⊓ agree s.H (s.Z^j) ⊓ agree s.F (weight s.Z j)

def clean (j : ℕ) := s.level j ⊓ orbit s.G s.Z (budget j)

def good (j : ℕ) : Submodule K W :=
  s.clean j ⊓ ⨅ i, agree (s.X i) (s.Z^(p.run j i))

def positive (j : ℕ) := s.level j ⊓ fixed (s.B p.first) ⊓ fixed (s.B p.second)

def reader (j : ℕ) : Submodule K W :=
  fixed s.D ⊓ agree s.L (s.Z^j) ⊓ agree s.T (weight s.Z j)

theorem good_le (j : ℕ) : s.good j ≤ s.level j := fun _ h => h.1.1
theorem clean_le (j : ℕ) : s.clean j ≤ s.G := fun _ h => origin h.2 (budget_pos j)

theorem initial {x : W} (h : x ∈ s.clean 0) : s.P x = x := by
  have hz := s.detect x (s.clean_le 0 h)
  rw [mem_agree.mp h.1.1.2,pow_zero,End.one_apply,sub_self,map_zero,mem_fixed.mp h.1.1.1] at hz
  exact (sub_eq_zero.mp hz.symm).symm

theorem initial_good : s.clean 0 ≤ s.good 0 := by
  intro x hx
  refine ⟨hx,(Submodule.mem_iInf _).mpr fun i => mem_agree.mpr ?_⟩
  have hu := s.init i x (s.clean_le 0 hx)
  rw [s.initial hx] at hu
  simpa [Machine.run] using hu

theorem weight_cancel {x : W} {j : ℕ} (hx : x ∈ s.clean j) :
    s.V (weight s.Z j x) = x := by
  rw [← mem_agree.mp hx.1.2,s.weightInv _ (s.clean_le j hx),mem_fixed.mp hx.1.1.1]

theorem test_on_good {j : ℕ} {x : W} (h : x ∈ s.good j) (i : ι) :
    s.B i x = if p.run j i = 0 then x else 0 := by
  have hx := mem_agree.mp ((Submodule.mem_iInf _).mp h.2 i)
  have hg := s.clean_le j h.1
  split
  next he =>
    have ht := s.test' i x hg
    rw [hx,he,pow_zero,End.one_apply,sub_self,map_zero] at ht
    exact (sub_eq_zero.mp ht.symm).symm
  next he =>
    have ht := s.test i x hg
    rw [hx] at ht
    have hc : Intertwines s.G s.Z s.Z ((s.B i).comp s.V) := s.commB i
    have he' := hc.erase h.1.2 (degree_le j) (Nat.pos_of_ne_zero he) (p.bounded j i) ht
    rw [comp_apply,s.weight_cancel h.1] at he'
    exact he'

theorem no_start {j : ℕ} {x : W} (h : x ∈ s.clean (j+1)) : s.P x = 0 := by
  have ht := s.kill x (s.clean_le _ h)
  rw [mem_agree.mp h.1.1.2] at ht
  have hc : Intertwines s.G s.Z s.Z (s.P.comp s.V) := s.commP
  have he := hc.erase h.2 (degree_le (j+1)) (Nat.succ_pos _) le_rfl ht
  rw [comp_apply,s.weight_cancel h] at he
  exact he

end System
end
end RankUniversal
