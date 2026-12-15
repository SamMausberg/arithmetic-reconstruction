import Arithmetic.Bases.Binary.RotaBinStripe

/-!
# Evaluating bilinear forms simultaneously on every projector pair

Vertex i of the first factor occupies bit 498i of a sparse mask. The
second factor is a dense 496-bit mask. Multiplication forms a packed
Cartesian product without carries.
-/
open Finset
namespace Rota.Field5.Binary
open Expansion

set_option exponentiation.threshold 1100
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def xMask : Idx → ℕ :=
  ![204583791292591926691396081575382549208529011407180575518006033900266475884974090617542369930984076593222635430161375266700549045759594884514604711935,
   204586912945874764251478141646585471500619837762257842030430557379806174453136930293066125295963151785808330418612160582593515022045517197336060559360,
   204586912993508866864733677275241687575827698042309315835267076661661814476239887806316653759800237840713549464437292919528087792524283863221885992960,
   204586912993508866875824356051724947012938900976501448036366003473230291996285751794748629267797526630718915166058986968149388674661829353561821020160,
   204586912993508866875824356051724947013540127877691549342705710506008362275290392833139602386039426524429674839456676954179202915159715459631740354560]
def uMask : Idx → ℕ :=
  ![120205009075167884019312405930476078592697344529286954497157973663536253739995925465382375005338231965054425375148849500622732586953711946667664277503,
   136389935143528360143911173181492476220437369526703225006900987769726240638235307979115658533301282127069322391394488668897019416584015135673138784938,
   163669530394807193616216800155762912830762753151436887711551505444711526213752048478062023538532489464627936124540593269564824270388066619090432478412,
   192552388699773051177246452754564619082381244165266363347218533259746864658914442882199180237073399332457951130542934261592414711634006719274318622960,
   203790854966296770117552665950356367453176158508517652263551213577969419231869973542889388693594194226168770859827685966261555615387804479591316258560]

theorem xBit : ∀ (i : Idx) (a : Vertex),
    (xMask i).testBit a.val = (xCode a).testBit i.val := by decide +kernel

theorem uBit : ∀ (i : Idx) (a : Vertex),
    (uMask i).testBit a.val = (uCode a).testBit i.val := by decide +kernel

def vBit (a : Vertex) (i j : Idx) :=
  (xCode a).testBit i.val && (uCode a).testBit j.val

theorem vBit_eq (a : Vertex) (i j : Idx) :
    scalar (vBit a i j) = vertexMatrix a i j := scalar_and _ _

def rowMask (i j : Idx) := xMask i &&& uMask j

theorem row_lt : ∀ (i j : Idx), rowMask i j < 2^496 := by decide +kernel

theorem row_bit (i j : Idx) (a : Vertex) :
    scalar ((rowMask i j).testBit a.val) = vertexMatrix a i j := by
  rw [rowMask,Nat.testBit_and,xBit,uBit]
  exact vBit_eq _ _ _

def grow (x : ℕ) :=
  (pack 496 (List.finRange 496) (fun _ ↦ 1) * x) &&& ones

theorem grow_eq {m : ℕ} (hm : m < 2^496) :
    grow m = pack 497 (List.finRange 496) (fun i ↦ if m.testBit i.val then 1 else 0) := by
  let A := pack 496 (List.finRange 496) (fun _ ↦ 1) * m
  obtain ⟨f,hf,h⟩ := mask_pack 497 A (List.nodup_finRange 496) 1 (by decide)
  have hs (i : Vertex) : f i ≤ 1 := hf i (by simp)
  rw [grow,ones,h]
  apply pack_congr
  intro i _
  have he := congrArg (fun n : ℕ ↦ n.testBit (498*i.val+0)) h
  have hb : ∀ j, f j < 2^498 := fun j ↦ lt_of_le_of_lt (hs j) (by decide)
  change (A &&& ones).testBit ((497+1)*i.val+0) =
    (pack 497 (List.finRange 496) f).testBit ((497+1)*i.val+0) at he
  rw [pack_fin_bit 497 hb i 0 (by decide), Nat.testBit_and, ones, pack_fin_bit 497
    (f := fun _ ↦ 1) (fun _ ↦ (by decide : 1 < 2^(497+1))) i 0 (by decide)] at he
  have hm' : m < 2^497 := hm.trans (by decide)
  have hg := pack_fin_bit 496 (n := 496) (f := fun _ ↦ m) (fun _ ↦ hm') i i.val (by omega)
  unfold A at he
  rw [pack_const, show (497+1)*i.val+0 = (496+1)*i.val+i.val by omega, hg] at he
  have hd : f i = 0 ∨ f i = 1 := by have := hs i; omega
  rcases hd with e|e <;> rw [e] at he ⊢ <;> cases h' : m.testBit i.val <;> simp [h'] at he ⊢

theorem cart_bit {m n : ℕ} (hm : m < 2^496) (hn : n < 2^496) (a b : Vertex) :
    (grow m * n).testBit (498*a.val+b.val) = (m.testBit a.val && n.testBit b.val) := by
  rw [grow_eq hm]
  have hp {α : Type} (l : List α) (f : α → ℕ) :
      pack 497 l f * n = pack 497 l (fun i ↦ f i * n) := by
    induction l with
    | nil => simp [pack]
    | cons x l ih => simp only [pack,add_mul,mul_assoc,ih]
  rw [hp,pack_bit]
  · cases e : m.testBit a.val <;> simp
  intro i
  have hn' : n < 2^498 := hn.trans (by decide)
  by_cases h : m.testBit i.val = true
  · rw [if_pos h,one_mul]; exact hn'
  · rw [if_neg h,zero_mul]; decide

def rectangle (t : Term) := grow (rowMask t.1.1 t.1.2) * rowMask t.2.1 t.2.2

theorem rectangle_bit (t : Term) (a b : Vertex) :
    scalar ((rectangle t).testBit (498*a.val+b.val)) =
    eval (unit t) (vertexMatrix a) (vertexMatrix b) := by
  rw [rectangle,cart_bit (row_lt _ _) (row_lt _ _),scalar_and,row_bit,row_bit,eval_unit]

def observe (d : Vertex) :=
  (xorL letters (fun i ↦ xorL letters (fun j ↦
    if vBit d i j then rowMask j i else 0))) % 2^496

theorem observe_lt (d : Vertex) : observe d < 2^496 :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

def probe (d : Vertex) (A : Mat K) :=
  ∑ i : Idx, ∑ j : Idx, vertexMatrix d i j * A j i

theorem observe_bit (d a : Vertex) :
    scalar ((observe d).testBit a.val) = probe d (vertexMatrix a) := by
  rw [observe,Nat.testBit_mod_two_pow]
  simp only [a.isLt,decide_true,Bool.true_and,xorL_bit,sumL_letters,probe]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← vBit_eq d i j]
  cases vBit d i j <;> simp [row_bit]

theorem exists_probe (d : Vertex) (X : Frame K) :
    ∃ a, probe d (X.proj a) ≠ 0 := by
  by_contra! h
  have hs : (∑ a, probe d (X.proj a)) = 0 := sum_eq_zero (fun a _ ↦ h a)
  unfold probe at hs
  rw [sum_comm] at hs
  have he (i : Idx) :
      (∑ a : Idx, ∑ j : Idx, vertexMatrix d i j * (X.proj a) j i) = vertexMatrix d i i := by
    rw [sum_comm]
    simp only [← mul_sum,Frame.proj,Matrix.of_apply,X.complete]
    simp
  simp_rw [he] at hs
  exact one_ne_zero ((vertex_trace d).symm.trans hs)

end Rota.Field5.Binary
