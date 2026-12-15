import Arithmetic.Bases.Binary.RotaBinPack

/-!
# Project nonempty rows of a packed binary relation

A 498-bit field holds a 496-bit row and two extra bits. After testing for
a nonempty row, the high bit is in position 498i+496. A shift by one and
reduction modulo 2^497−1 sends it to bit i with no collisions.
-/
namespace Rota.Field5.Binary

set_option exponentiation.threshold 600

def ones : ℕ := pack 497 (List.finRange 496) (fun _ ↦ 1)

def step (F S W : ℕ) : ℕ :=
  let R := (F ^^^ (ones * (2^496 - 1))) &&& (ones * (S &&& W))
  S &&& (((R + ones * (2^496 - 1)) &&& (ones * 2^496)) * 2 % (2^497 - 1))

variable {α : Type*}

lemma pack_index (w : ℕ) {l : List α} {f : α → ℕ} (hf : ∀ x ∈ l, f x < 2^(w+1))
    {a b : ℕ} (ha : a < l.length) (hb : b < w+1) :
    (pack w l f).testBit ((w+1)*a+b) = (f l[a]).testBit b := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.forall_mem_cons] at hf
    rw [pack,add_comm (f x),Nat.testBit_two_pow_mul_add _ hf.1]
    cases a with
    | zero => simp [hb]
    | succ a =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at ha
      rw [Nat.mul_succ,add_right_comm,if_neg (by omega),Nat.add_sub_cancel]
      exact ih hf.2 ha

lemma pack_fin_bit (w : ℕ) {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ i, f i < 2^(w+1)) (i : Fin n) (b : ℕ) (hb : b < w+1) :
    (pack w (List.finRange n) f).testBit ((w+1)*i.val+b) = (f i).testBit b := by
  have he := pack_index w (l := List.finRange n) (fun a _ ↦ hf a)
    (a := i.val) (by simp) hb
  simpa using he

theorem pack_bit {f : Fin 496 → ℕ} (hf : ∀ i, f i < 2^498) (i j : Fin 496) :
    (pack 497 (List.finRange 496) f).testBit (498*i.val+j.val) = (f i).testBit j.val :=
  pack_fin_bit 497 hf i j.val (by omega)

lemma pack_congr (w : ℕ) {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x = g x) :
    pack w l f = pack w l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    rw [pack,pack,h.1,ih h.2]

lemma mask_pack (w : ℕ) (A : ℕ) {l : List α} (hl : l.Nodup) (k : ℕ)
    (hk : k < 2^(w+1)) :
    ∃ f : α → ℕ, (∀ x ∈ l, f x ≤ k) ∧
      A &&& pack w l (fun _ ↦ k) = pack w l f := by
  classical
  induction l generalizing A with
  | nil => exact ⟨fun _ ↦ 0, by simp,by simp [pack]⟩
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨g,hg,he⟩ := ih (A / 2^(w+1)) hl
    let y := A % 2^(w+1) &&& k
    let f (a : α) := if a = x then y else g a
    have hy : y ≤ k := Nat.and_le_right
    have ht (a) (ha : a ∈ l) : f a = g a := if_neg (by rintro rfl; contradiction)
    refine ⟨f,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simpa [f] using hy
      rw [ht a ha]
      exact hg _ ha
    · rw [pack,pack,pack_congr w ht,show f x = y by simp [f]]
      conv => lhs; lhs; rw [← Nat.mod_add_div A (2^(w+1))]
      rw [digit_and (Nat.mod_lt _ (Nat.two_pow_pos _)) hk,he]


namespace Project

lemma fold_mod (l : List α) (b : α → ℕ) :
    pack 497 l (fun i ↦ 2^496 * b i) * 2 ≡ pack 0 l b [MOD 2^497-1] := by
  have h := Nat.modEq_sub (show 1 ≤ 2^497 from Nat.two_pow_pos _)
  have h' : 2 ^ 498 ≡ 2 [MOD 2^497-1] := by
    simpa only [one_mul] using h.mul (Nat.ModEq.refl 2)
  induction l with
  | nil => exact Nat.ModEq.refl _
  | cons x l ih =>
    rw [pack,pack,add_mul,mul_assoc (2^(497+1)),
      show 2^496 * b x * 2 = 2^497 * b x by rw [mul_right_comm,← pow_succ]]
    have hh := h.mul (Nat.ModEq.refl (b x))
    rw [one_mul] at hh
    exact hh.add (h'.mul ih)

lemma bit_bound (l : List α) (b : α → ℕ) (hb : ∀ i, b i < 2) :
    pack 0 l b < 2^l.length := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    rw [pack,List.length_cons,pow_succ]
    have := hb x
    omega

lemma mask_eq {r : ℕ} (h : r < 2^496) :
    (r + (2^496-1)) &&& 2^496 = 2^496 * (if 1 ≤ r then 1 else 0) := by
  rw [digit_top h (by decide)]
  split <;> simp

def folded (R : ℕ) :=
  ((R + ones * (2^496 - 1)) &&& (ones * 2^496)) * 2 % (2^497 - 1)

lemma fold_eq {f : Fin 496 → ℕ} (hf : ∀ i, f i < 2^496) :
    folded (pack 497 (List.finRange 496) f) =
      pack 0 (List.finRange 496) (fun i ↦ if 1 ≤ f i then 1 else 0) := by
  let b : Fin 496 → ℕ := fun i ↦ if 1 ≤ f i then 1 else 0
  have hb : ∀ i, b i < 2 := by intro i; unfold b; split <;> decide
  have h : pack 0 (List.finRange 496) b < 2^497 - 1 := by
    have hh := bit_bound (List.finRange 496) b hb
    rw [List.length_finRange] at hh
    omega
  have ha (i : Fin 496) (_ : i ∈ List.finRange 496) :
      f i + (2^496-1) < 2^(497+1) := by have := hf i; omega
  rw [folded,ones,pack_const,pack_const,pack_add,
    pack_and _ _ _ _ ha (fun _ _ ↦ by decide),pack_congr _ (fun i _ ↦ mask_eq (hf i))]
  exact Eq.trans (fold_mod (List.finRange 496) b) (Nat.mod_eq_of_lt h)

lemma fold_bit {A k i j : ℕ} (hk : k < 2^496) (hi : i < 496) (hj : j < 496)
    (h : (A &&& (ones*k)).testBit (498*i+j) = true) :
    (folded (A &&& (ones*k))).testBit i = true := by
  have hk' : k < 2^(497+1) := by omega
  obtain ⟨f,hf,he⟩ := mask_pack 497 A (List.nodup_finRange 496) k hk'
  have hf' : ∀ i, f i < 2^496 := fun i ↦ lt_of_le_of_lt (hf i (by simp)) hk
  have hf'' : ∀ i, f i < 2^498 := fun i ↦ lt_of_le_of_lt (hf i (by simp)) hk'
  rw [ones,pack_const,he,pack_bit hf'' ⟨i,hi⟩ ⟨j,hj⟩] at h
  have hp : 1 ≤ f ⟨i,hi⟩ := le_trans (Nat.two_pow_pos _) (Nat.ge_two_pow_of_testBit h)
  rw [ones,pack_const,he,fold_eq hf']
  have hb : ∀ t, (if 1 ≤ f t then 1 else 0) < 2^(0+1) := by
    intro t
    split <;> decide
  simpa [hp] using pack_fin_bit 0 hb ⟨i,hi⟩ 0 (by decide)

end Project


lemma ones_bit {i j k : ℕ} (hi : i < 496) (hj : j < 496) (hk : k < 2^496) :
    (ones * k).testBit (498*i+j) = k.testBit j := by
  rw [ones,pack_const]
  exact pack_bit (fun _ ↦ show k < 2^498 by omega) ⟨i,hi⟩ ⟨j,hj⟩

theorem step_bit {F S W i j : ℕ} (hi : i < 496) (hj : j < 496) (hw : W < 2^496)
    (hiS : S.testBit i = true) (hjS : S.testBit j = true) (hjW : W.testBit j = true)
    (hf : F.testBit (498*i+j) = false) : (step F S W).testBit i = true := by
  have hk : S &&& W < 2^496 := Nat.and_lt_two_pow _ hw
  unfold step
  rw [Nat.testBit_and,hiS,Bool.true_and]
  apply Project.fold_bit (j := j) hk hi hj
  rw [Nat.testBit_and,Nat.testBit_xor,hf,ones_bit hi hj (by decide),ones_bit hi hj hk,
    Nat.testBit_and,hjS,hjW,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  rfl

end Rota.Field5.Binary
