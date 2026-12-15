import Arithmetic.Rank.Machines.RankClockBounds
import Arithmetic.Rank.Machines.RankClockSpaces

/-!
A fixed system of linear-map identities in a common finite-dimensional
space. Every identity is required on the common subspace G, or on G × G
for a block identity. The codimension of G is charged to the cost.
-/

namespace RankClock
open Module LinearMap
noncomputable section

structure System (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  G : Submodule K W
  A : End K W
  P : End K W
  H : End K W
  Z : End K W
  S : W × W →ₗ[K] W
  S' : W →ₗ[K] W × W
  U : W × W →ₗ[K] W
  J : W →ₗ[K] W × W
  X : End K W
  B : End K W
  C : End K W
  Q : End K W
  D : End K W
  L : End K W
  R : End K (W × W)
  M : End K (W × W)
  kill : ∀ x ∈ G, P (H x) = 0
  detect : ∀ x ∈ G, Z (H x) = A x - P x
  start : ∀ x ∈ G, ∀ y ∈ G, S' (S (x,y)) = (P x,P y)
  undo : ∀ x ∈ G, ∀ y ∈ G, J (U (x,y)) = (A x-P x,A y-P y)
  active : ∀ x ∈ G, ∀ y ∈ G, A (U (x,y)) = U (x,y)
  clock : ∀ x ∈ G, ∀ y ∈ G, H (U (x,y)) + U (x,y) = U (H x,H y)
  initX : ∀ x ∈ G, X (P x) = 0
  initB : ∀ x ∈ G, B (P x) = P x
  test : ∀ x ∈ G, Q (X x) = 0
  test' : ∀ x ∈ G, C (X x) = x - Q x
  stepX : ∀ x ∈ G, (X.prodMap X) (J x) =
    J (X x - x + (H (B (Q x)) + B (Q x)))
  stepB : ∀ x ∈ G, (B.prodMap B) (J x) = J (B x + Q x)
  readUndo : ∀ x ∈ G, ∀ y ∈ G, M (R (x,y)) = (D x,D y)
  readA : ∀ x ∈ G, ∀ y ∈ G, A (R (x,y)).1 = (R (x,y)).1
  readQ : ∀ x ∈ G, ∀ y ∈ G, Q (R (x,y)).1 = (R (x,y)).1
  readD : ∀ x ∈ G, ∀ y ∈ G, D (R (x,y)).2 = (R (x,y)).2
  readClock : ∀ x ∈ G, ∀ y ∈ G,
    (H (R (x,y)).1, L (R (x,y)).2 - (R (x,y)).2) = R (L x,L y)

namespace System
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (s : System K W)

def V (j : ℕ) : Submodule K W := fixed s.A ⊓ eig s.H (j:K)
def good (j : ℕ) : Submodule K W :=
  s.V j ⊓ s.G ⊓ eig s.X ((tick j).1:K) ⊓ eig s.B ((tick j).2:K)
def pos (j : ℕ) : Submodule K W := s.V j ⊓ fixed s.Q
def reader (j : ℕ) : Submodule K W := fixed s.D ⊓ eig s.L (j:K)

theorem good_le (j : ℕ) : s.good j ≤ s.V j := fun _ h => h.1.1.1

theorem initial {x : W} (h : x ∈ s.V 0 ⊓ s.G) : s.P x = x := by
  have hz := s.detect x h.2
  have hh := mem_eig.mp h.1.2
  rw [hh,Nat.cast_zero,zero_smul,map_zero,mem_fixed.mp h.1.1] at hz
  exact (sub_eq_zero.mp hz.symm).symm

theorem initial_good : s.V 0 ⊓ s.G ≤ s.good 0 := by
  intro x hx
  have hu := s.initX x hx.2
  have hv := s.initB x hx.2
  rw [s.initial hx] at hu hv
  exact ⟨⟨hx,mem_eig.mpr (by simpa [tick] using hu)⟩,
    mem_eig.mpr (by simpa [tick] using hv)⟩

variable [CharZero K]

theorem test_on_good {j : ℕ} {x : W} (h : x ∈ s.good j) :
    s.Q x = (emit j:K) • x := by
  have hx := mem_eig.mp h.1.2
  have hg := h.1.1.2
  by_cases he : (tick j).1 = 0
  · have ht := s.test' x hg
    rw [hx,he,Nat.cast_zero,zero_smul,map_zero] at ht
    simpa [emit, he] using (sub_eq_zero.mp ht.symm).symm
  · have ht := s.test x hg
    rw [hx,map_smul] at ht
    have hn : ((tick j).1:K) ≠ 0 := Nat.cast_ne_zero.mpr he
    simpa [emit,he] using (smul_eq_zero.mp ht).resolve_left hn

theorem advance_X {j : ℕ} {x : W} (h : x ∈ s.good j) :
    (s.X.prodMap s.X) (s.J x) = ((tick (j+1)).1:K) • (s.J x) := by
  rw [s.stepX x h.1.1.2, s.test_on_good h, mem_eig.mp h.1.2,
    map_smul, mem_eig.mp h.2,map_smul,map_smul,mem_eig.mp h.1.1.1.2,
    next_count]
  simp only [map_add,map_sub,map_smul,sub_smul,add_smul,one_smul,mul_smul]
  simp only [smul_comm (emit j:K) ((tick j).2:K), smul_comm (emit j:K) (j:K),
    smul_comm ((tick j).2:K) (j:K)]

theorem advance_B {j : ℕ} {x : W} (h : x ∈ s.good j) :
    (s.B.prodMap s.B) (s.J x) = ((tick (j+1)).2:K) • (s.J x) := by
  rw [s.stepB x h.1.1.2, s.test_on_good h, mem_eig.mp h.2,next_index]
  simp only [map_add,map_smul,add_smul]

theorem no_start {j : ℕ} {x : W} (h : x ∈ s.V (j+1) ⊓ s.G) : s.P x = 0 := by
  have hz := s.kill x h.2
  rw [mem_eig.mp h.1.2,map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem back {j : ℕ} {x y : W} (hx : x ∈ s.V (j+1) ⊓ s.G) (hy : y ∈ s.V (j+1) ⊓ s.G) :
    s.J (s.U (x,y)) = (x,y) := by
  rw [s.undo x hx.2 y hy.2,mem_fixed.mp hx.1.1,mem_fixed.mp hy.1.1,
    s.no_start hx, s.no_start hy,sub_zero,sub_zero]

omit [CharZero K] in
theorem into {j : ℕ} {x y : W} (hx : x ∈ s.V (j+1) ⊓ s.G) (hy : y ∈ s.V (j+1) ⊓ s.G) :
    s.U (x,y) ∈ s.V j := by
  refine ⟨mem_fixed.mpr (s.active x hx.2 y hy.2),mem_eig.mpr ?_⟩
  have h := s.clock x hx.2 y hy.2
  rw [mem_eig.mp hx.1.2,mem_eig.mp hy.1.2,← Prod.smul_mk,map_smul,
    Nat.cast_add,Nat.cast_one,add_smul,one_smul] at h
  exact add_right_cancel h

theorem transfer_good {j : ℕ} {x y : W}
    (hx : x ∈ s.V (j+1) ⊓ s.G) (hy : y ∈ s.V (j+1) ⊓ s.G)
    (h : s.U (x,y) ∈ s.good j) : x ∈ s.good (j+1) ∧ y ∈ s.good (j+1) := by
  have ha := s.advance_X h
  have hb := s.advance_B h
  rw [s.back hx hy,prodMap_apply,Prod.smul_mk] at ha hb
  exact ⟨⟨⟨hx,mem_eig.mpr (congrArg Prod.fst ha)⟩,mem_eig.mpr (congrArg Prod.fst hb)⟩,
    ⟨⟨hy,mem_eig.mpr (congrArg Prod.snd ha)⟩,mem_eig.mpr (congrArg Prod.snd hb)⟩⟩

omit [CharZero K] in
theorem read_into {j : ℕ} {x y : W} (hx : x ∈ s.reader j ⊓ s.G) (hy : y ∈ s.reader j ⊓ s.G) :
    s.R (x,y) ∈ (s.pos j).prod (s.reader (j+1)) := by
  have hz := s.readClock x hx.2 y hy.2
  rw [mem_eig.mp hx.1.2,mem_eig.mp hy.1.2,← Prod.smul_mk,map_smul] at hz
  refine ⟨⟨⟨mem_fixed.mpr (s.readA x hx.2 y hy.2),mem_eig.mpr (congrArg Prod.fst hz)⟩,
    mem_fixed.mpr (s.readQ x hx.2 y hy.2)⟩,⟨mem_fixed.mpr (s.readD x hx.2 y hy.2),
      mem_eig.mpr ?_⟩⟩
  rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  exact sub_eq_iff_eq_add.mp (congrArg Prod.snd hz)

end System
end
end RankClock
