import Arithmetic.Bases.FinalRow.RotaSixPair
import Arithmetic.Bases.FinalRow.RotaSixParts
import Arithmetic.Bases.FinalRow.RotaSixParity

/-! The two uses of parity reduction. First remove the signs in
the marked expansion. Then identify the quadratic determinants. -/
open Matrix Finset
namespace Rota.Six
open Bits

def binaryLetter (a : Decorated) :=
  if a.2 = 1 ∨ a.2 = -1 then letter a.1 else none

def packed (x : Word × Atom) :=
  Bits.raw (mask (pairWord x.2.1 x.1)) x.2.2.1 x.2.2.2

noncomputable section
variable {K : Type*} [Field K]

lemma rep_letter (v : Atom → K) (a : Atom) :
    Represents (decode code v) (letter a) (v a) :=
  rep_decoded code v (fun _ _ e => congrArg _ (code_inj e)) a

lemma rep_binary (h2 : (2 : K) = 0) (X B : Mat K) (s : Perm) (a : Decorated) :
    Represents (decode code (value X B s)) (binaryLetter a) (contribution X B s a) := by
  unfold binaryLetter contribution
  split
  · rename_i h
    have ho : (a.2 : K) = 1 := by
      rcases h with h|h
      · simp [h]
      simp only [h,Int.cast_neg,Int.cast_one]
      exact neg_eq_of_add_eq_zero_left (by rw [← one_add_one_eq_two] at h2; exact h2)
    rw [ho,one_mul]
    exact rep_letter _ _
  intro n hn
  contradiction

lemma core_relations (h2 : (2 : K) = 0) {X B : Mat K} (h : Relations X B)
    (he : fold atoms binaryLetter = fold core letter) (hp : (fold core letter).isSome)
    (s : Perm) : sumL core (value X B s) = 0 := by
  have ha := rep_fold h2 atoms binaryLetter (contribution X B s) (fun a _ => rep_binary h2 X B s a)
  have hb := rep_fold h2 core letter (value X B s) (fun a _ => rep_letter _ a)
  exact (ha.unique hb he hp).symm.trans (h 1 s)

def minorValue (X B : Mat K) (z : Word × Atom) := quadratic X B z.1 z.2

lemma values_equal (h2 : (2 : K) = 0) (X B : Mat K)
    (z z' : Word × Atom) (h : packed z = packed z') :
    minorValue X B z = minorValue X B z' := by
  unfold packed at h
  obtain ⟨e,i,j⟩ := Bits.raw_inj h
  unfold minorValue quadratic
  rw [det_same h2 X e,i,j]

def interpret (X B : Mat K) := decode packed (minorValue X B)

lemma rep_point (h2 : (2 : K) = 0) (X B : Mat K) (p : Word) (a : Atom) :
    Represents (interpret X B) (point a.1 p a.2.1 a.2.2) (quadratic X B p a) := by
  simp only [point]
  split
  · exact rep_decoded packed (minorValue X B) (values_equal h2 X B) (p,a)
  rename_i h
  rw [different_iff] at h
  obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp h
  rw [quadratic,Matrix.det_zero_of_row_eq hn (quad_row X he),zero_mul]
  exact rep_zero _

lemma rep_mark (h2 : (2 : K) = 0) (X B : Mat K) (p : Word) (a : Atom) :
    Represents (interpret X B) (mark (p,id) a) (quadratic X B p a) :=
  rep_point h2 X B p a

lemma rep_quick (h2 : (2 : K) = 0) (X B : Mat K) (p : Word) (r : Perm) (a : Atom) :
    Represents (interpret X B) (quick (p,r) a) (quadratic (rows r X) (both r B) p a) := by
  have he : quad (rows r X) a.1 p = quad X (r ∘ a.1) (r ∘ p) := by ext i j; rfl
  rw [quadratic,he]
  have hh := rep_decoded packed (minorValue X B) (values_equal h2 X B)
    (r ∘ p,(r ∘ a.1, r a.2.1, r a.2.2))
  simp only [minorValue,quadratic] at hh
  exact hh

lemma reduced (h2 : (2 : K) = 0) {X B : Mat K}
    (h : ∀ s, sumL core (value X B s) = 0) (t : Piece) :
    sumL t.short (quadratic X B t.p) = 0 := by
  have ha := rep_fold h2 core (mark (t.p,id)) (quadratic X B t.p) (fun a _ => rep_mark h2 X B t.p a)
  have hb := rep_fold h2 t.short (quick (t.p,id)) (quadratic X B t.p)
    (fun a _ => rep_quick h2 X B t.p 1 a)
  exact (ha.unique hb t.reduction t.valid).symm.trans (quadratic_zero h2 t.p core h)

def AllCore (X B : Mat K) :=
  ∀ r s : Perm, sumL core (value (rows r X) (both r B) s) = 0

lemma rep_batch (h2 : (2 : K) = 0) {X B : Mat K} (h : AllCore X B)
    (t : Piece) (L : List Word) (hl : good L = true) :
    Represents (interpret X B) (batch t L) 0 := by
  have hall : sumL L (fun _ => (0 : K)) = 0 := by simp [sumL]
  rw [← hall]
  apply rep_fold h2
  intro w hw
  have hw' : Function.Injective (fun i => (w i).val) :=
    (different_iff _).mp (List.all_eq_true.mp hl w hw)
  have hi : Function.Injective w := fun _ _ he => hw' (congrArg Fin.val he)
  let r := Equiv.ofBijective w (hi.bijective_of_nat_card_le le_rfl)
  have hh := rep_fold h2 t.short (quick (t.p,r))
    (quadratic (rows r X) (both r B) t.p) (fun a _ => rep_quick h2 X B t.p r a)
  rw [reduced h2 (h r) t] at hh
  exact hh

theorem rep_total (h2 : (2 : K) = 0) {X B : Mat K} (h : AllCore X B)
    (L : List (Piece × List Word)) (hl : legal L = true) :
    Represents (interpret X B) (total L) 0 := by
  have hall : sumL L (fun _ => (0 : K)) = 0 := by simp [sumL]
  rw [← hall]
  apply rep_fold h2
  intro x hx
  exact rep_batch h2 h x.1 x.2 (List.all_eq_true.mp hl x hx)

end
end Rota.Six
