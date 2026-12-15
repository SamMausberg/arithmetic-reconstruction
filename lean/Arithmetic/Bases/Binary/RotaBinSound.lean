import Arithmetic.Bases.Binary.RotaBinRun
import Arithmetic.Bases.Binary.RotaBinTable
import Arithmetic.Bases.FinalRow.RotaFieldBridge

/-!
# Soundness of the binary certificate checker

Failure of every trial forces all pair tests to vanish on the projectors
of the two free frames. A trace witness must meet each frame. Hence
every pruning step retains all vertices of those frames.
-/
namespace Rota.Field5.Binary
open Expansion
set_option maxRecDepth 5000
set_option maxHeartbeats 250000

theorem maskFor_bit {z : Idx → ℕ} {p w : Word} (hw : w ∈ choices z p) (a b : Vertex) :
    scalar ((maskFor w).testBit (498*a.val+b.val)) =
      sumL (atoms id w 0 1) (Atom.value (vertexMatrix a) (vertexMatrix b)) := by
  rw [maskFor, xorL_bit, ← eval_code, sparse_cert hw, eval_xorL]
  exact sumL_congr _ (fun t ↦ rectangle_bit t a b)

def Clear (F : ℕ) (X Y : Frame K) : Prop :=
  ∀ (a b : Vertex) (i j : Idx), vertexMatrix a = X.proj i → vertexMatrix b = Y.proj j →
    F.testBit (498*a.val+b.val) = false

def Present (S : ℕ) (X : Frame K) : Prop :=
  ∀ i : Idx, ∃ a : Vertex, vertexMatrix a = X.proj i ∧ S.testBit a.val = true

theorem clear_edges {z : Idx → ℕ} {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 (decode z) X Y) (k : ℕ) :
    Clear (edges z k) (Frame.ofMatrix X hx) (Frame.ofMatrix Y hy) := by
  intro a b i j ha hb
  rw [edges]
  split
  · rw [Nat.zero_testBit]
  next p hp =>
    obtain ⟨hk,hp⟩ := List.getElem?_eq_some_iff.mp hp
    have hm : p ∈ permList := hp ▸ List.getElem_mem hk
    let r := Equiv.ofBijective p (permList_bijective p hm)
    rw [← scalar_eq_zero,xorL_bit]
    refine Eq.trans (sumL_congr_mem (fun w hw ↦ maskFor_bit hw a b)) ?_
    rw [ha,hb]
    exact forms_vanish hx hy hn r i j

theorem clear_forbidden {z : Idx → ℕ} {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 (decode z) X Y) (l : List ℕ) :
    Clear (forbidden z l) (Frame.ofMatrix X hx) (Frame.ofMatrix Y hy) := by
  induction l with
  | nil => exact fun _ _ _ _ _ _ ↦ Nat.zero_testBit _
  | cons k l ih =>
    intro a b i j ha hb
    rw [forbidden,Nat.testBit_or,clear_edges hx hy hn k a b i j ha hb,ih a b i j ha hb]
    rfl

theorem present_all (X : Frame K) : Present (2^496-1) X := by
  intro i
  obtain ⟨a,ha⟩ := vertex_of_proj X i
  exact ⟨a,ha,by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true a.isLt⟩

theorem Present.observe {S : ℕ} {X : Frame K} (h : Present S X) (d : Vertex) :
    ∃ (a : Vertex) (i : Idx), vertexMatrix a = X.proj i ∧
      S.testBit a.val = true ∧ (observe d).testBit a.val = true := by
  obtain ⟨i,hi⟩ := exists_probe d X
  obtain ⟨a,ha,hS⟩ := h i
  refine ⟨a,i,ha,hS,?_⟩
  rw [← ha, ← observe_bit] at hi
  exact Bool.eq_true_of_not_eq_false (fun he ↦ hi (scalar_eq_zero.mpr he))

theorem present_step {S F : ℕ} {X Y : Frame K}
    (hc : Clear F X Y) (hx : Present S X) (hy : Present S Y) (d : Vertex) :
    Present (step F S (observe d)) X := by
  obtain ⟨b,j,hb,hS,hW⟩ := hy.observe d
  intro i
  obtain ⟨a,ha,hA⟩ := hx i
  exact ⟨a,ha,step_bit a.isLt b.isLt (observe_lt d) hA hS hW (hc a b i j ha hb)⟩

theorem present_retain {F : ℕ} {X Y : Frame K}
    (hc : Clear F X Y) (hd : Clear F Y X) (l : List Vertex) {S : ℕ}
    (hx : Present S X) (hy : Present S Y) : Present (retain F l S) X := by
  induction l generalizing S with
  | nil => exact hx
  | cons d l ih =>
    exact ih (present_step hc hx hy d) (present_step hd hy hx d)

private theorem obstruct {F : ℕ} {X Y : Frame K}
    (hc : Clear F X Y) (hd : Clear F Y X) (l : List Vertex) (d : Vertex)
    (he : retain F l (2^496-1) &&& observe d = 0) : False := by
  have h := present_retain hc hd l (present_all _) (present_all _)
  obtain ⟨a,i,_,ha,hd⟩ := h.observe d
  have he' := congrArg (fun n : ℕ ↦ n.testBit a.val) he
  simp only [Nat.testBit_and,ha,hd,Nat.zero_testBit] at he'
  contradiction

theorem check_sound {c : Certificate} (hc : check c = true) {X Y : Mat K}
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : Prefix 1 (decode c.z) X Y := by
  by_contra hn
  have hn' : ¬ Prefix 1 (decode c.z) Y X := fun h ↦ hn h.swap
  simp only [check,beq_iff_eq] at hc
  exact obstruct (clear_forbidden hx hy hn c.tests) (clear_forbidden hy hx hn' c.tests)
    c.witnesses c.last hc

end Rota.Field5.Binary
