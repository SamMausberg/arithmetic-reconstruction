import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Low rank on the Boolean cube

A weight is arbitrary, possibly signed and with vanishing total mass.
Degree is specified using cylinders. A diagonal minor obtained by
polynomial row and column combinations is a certificate of rank.
-/
namespace Moments16
open Finset
open scoped Classical
noncomputable section

abbrev Point (ι : Type) := ι → Bool
variable {ι K : Type} [Field K]

def cyl (s : Finset (ι × Bool)) : Point ι → K :=
  fun x => if ∀ l ∈ s, x l.1 = l.2 then 1 else 0

@[simp] theorem cyl_empty : (cyl (∅ : Finset (ι × Bool)) : Point ι → K) = 1 := by
  ext x
  simp [cyl]

theorem cyl_union (s t : Finset (ι × Bool)) :
    (cyl (s ∪ t) : Point ι → K) = cyl s * cyl t := by
  ext x
  simp only [cyl, Pi.mul_apply, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem cyl_single (i : ι) (b : Bool) (x : Point ι) :
    (cyl {(i,b)} x : K) = if x i = b then 1 else 0 := by simp [cyl]

inductive Poly (d : ℕ) : (Point ι → K) → Prop
  | basic (s : Finset (ι × Bool)) (hs : s.card ≤ d) : Poly d (cyl s)
  | add {f g : Point ι → K} : Poly d f → Poly d g → Poly d (f + g)
  | scale {f : Point ι → K} (a : K) : Poly d f → Poly d (fun x => a * f x)

variable {d e : ℕ} {f g : Point ι → K}

theorem Poly.one : Poly d (1 : Point ι → K) := by
  simpa using (Poly.basic (K := K) (d := d) (∅ : Finset (ι × Bool)) (by simp))

theorem Poly.zero : Poly d (0 : Point ι → K) := by
  simpa using (Poly.one (ι := ι) (K := K) (d := d)).scale 0

theorem Poly.sub (hf : Poly d f) (hg : Poly d g) : Poly d (f - g) := by
  simpa [sub_eq_add_neg, Pi.neg_def] using hf.add (hg.scale (-1))

theorem Poly.mono (hf : Poly d f) (h : d ≤ e) : Poly e f := by
  induction hf with
  | basic s hs => exact Poly.basic s (hs.trans h)
  | add _ _ i j => exact i.add j
  | scale a _ i => exact i.scale a

theorem Poly.mul (hf : Poly d f) (hg : Poly e g) : Poly (d+e) (f*g) := by
  induction hf with
  | add _ _ i j => rw [add_mul]; exact i.add j
  | scale a _ i =>
    convert i.scale a using 1
    ext x
    simp [mul_assoc]
  | basic s hs =>
    induction hg with
    | add _ _ i j => rw [mul_add]; exact i.add j
    | scale a _ i =>
      convert i.scale a using 1
      ext x
      simp [mul_left_comm]
    | basic t ht =>
      rw [← cyl_union]
      exact Poly.basic _ ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))

theorem Poly.sum {J : Type} (s : Finset J) (F : J → Point ι → K)
    (h : ∀ i ∈ s, Poly d (F i)) : Poly d (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.zero (ι := ι) (K := K) (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

variable [Fintype ι]
def avg (w f : Point ι → K) : K := ∑ x, w x * f x

def Agree (d : ℕ) (w v : Point ι → K) : Prop :=
  ∀ f, Poly d f → avg w f = avg v f

def supp (w : Point ι → K) := univ.filter (fun x => w x ≠ 0)

@[simp] theorem mem_supp (w : Point ι → K) (x : Point ι) :
    x ∈ supp w ↔ w x ≠ 0 := by simp [supp]

variable {w v : Point ι → K}

theorem avg_add : avg w (f + g) = avg w f + avg w g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub : avg w (f - g) = avg w f - avg w g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale (a : K) : avg w (fun x => a * f x) = a * avg w f := by
  simp [avg, Finset.mul_sum, mul_left_comm]

theorem avg_eq_zero (h : ∀ x ∈ supp w, f x = 0) : avg w f = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases e : w x = 0
  · simp [e]
  · simp [h x ((mem_supp _ _).2 e)]

theorem Agree.of_cyl (h : ∀ s : Finset (ι × Bool), s.card ≤ d →
    avg w (cyl s) = avg v (cyl s)) : Agree d w v := by
  intro f hf
  induction hf with
  | basic s hs => exact h s hs
  | add _ _ i j => rw [avg_add, avg_add, i, j]
  | scale a _ i => rw [avg_scale, avg_scale, i]

theorem Agree.mono (h : Agree d w v) (he : e ≤ d) : Agree e w v :=
  fun f hf => h f (hf.mono he)

def cut (w : Point ι → K) (i : ι) (b : Bool) : Point ι → K :=
  fun x => if x i = b then w x else 0

theorem supp_cut (i : ι) (b : Bool) :
    supp (cut w i b) = (supp w).filter fun x => x i = b := by
  ext x
  by_cases h : x i = b <;> simp [cut, h]

theorem avg_cut (i : ι) (b : Bool) :
    avg (cut w i b) f = avg w (cyl {(i,b)} * f) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i = b <;> simp [cut, cyl_single, h]

theorem Agree.cut (h : Agree (d+1) w v) (i : ι) (b : Bool) :
    Agree d (cut w i b) (cut v i b) := by
  intro f hf
  rw [avg_cut, avg_cut]
  apply h
  rw [Nat.add_comm]
  exact (Poly.basic {(i,b)} (by simp : ({(i,b)} : Finset (ι × Bool)).card ≤ 1)).mul hf

/-- Interpolation in dual form. -/
theorem vanishing_support (hw : w ≠ 0) (h : Agree d w 0) :
    2^(d+1) ≤ (supp w).card := by
  have two (v : Point ι → K) (z : v ≠ 0) (hz : avg v 1 = 0) :
      ∃ x ∈ supp v, ∃ y ∈ supp v, x ≠ y := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp z
    have hx' : x ∈ supp v := (mem_supp _ _).2 hx
    refine ⟨x, hx', ?_⟩
    by_contra bad
    apply hx
    unfold avg at hz
    rw [Finset.sum_eq_single_of_mem x (mem_univ _)] at hz
    · simpa using hz
    · intro y _ hy
      have vy : v y = 0 := by
        by_contra ne
        exact bad ⟨y,(mem_supp _ _).2 ne,Ne.symm hy⟩
      simp [vy]
  induction d generalizing w with
  | zero =>
    obtain ⟨x,hx,y,hy,ne⟩ := two w hw (by rw [h _ Poly.one]; simp [avg])
    have sub : ({x,y} : Finset (Point ι)) ⊆ supp w := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hx,hy⟩
    simpa [ne] using Finset.card_le_card sub
  | succ d ih =>
    obtain ⟨x,hx,y,hy,ne⟩ := two w hw (by rw [h _ Poly.one]; simp [avg])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    have side (z : Point ι) (hz : z ∈ supp w) :
        2^(d+1) ≤ (supp (cut w i (z i))).card := by
      apply ih
      · intro eq
        have H := congrFun eq z
        exact (mem_supp _ _).1 hz (by simpa [cut] using H)
      · have aux : cut (0 : Point ι → K) i (z i) = 0 := by ext; simp [cut]
        simpa [aux] using h.cut i (z i)
    have hs := Nat.add_le_add (side x hx) (side y hy)
    have dis : Disjoint (supp (cut w i (x i))) (supp (cut w i (y i))) := by
      rw [supp_cut, supp_cut]
      exact Finset.disjoint_left.mpr fun z hz hz' =>
        hi (((mem_filter.mp hz).2).symm.trans (mem_filter.mp hz').2)
    have sub : supp (cut w i (x i)) ∪ supp (cut w i (y i)) ⊆ supp w := by
      rw [supp_cut, supp_cut]
      exact Finset.union_subset (filter_subset _ _) (filter_subset _ _)
    rw [pow_succ, Nat.mul_two]
    rw [← Finset.card_union_of_disjoint dis] at hs
    exact hs.trans (Finset.card_le_card sub)

theorem sparse_unique (h : Agree d w v)
    (hc : (supp w).card + (supp v).card < 2^(d+1)) : w = v := by
  by_contra ne
  have eq : Agree d (w-v) 0 := by
    intro f hf
    simp only [avg, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    exact sub_eq_zero.mpr (h _ hf)
  have sub : supp (w-v) ⊆ supp w ∪ supp v := by
    intro x hx
    simp only [mem_union, mem_supp] at *
    by_cases hw : w x = 0
    · exact Or.inr (by simpa [hw] using hx)
    · exact Or.inl hw
  exact (Nat.not_le_of_lt hc) ((vanishing_support (sub_ne_zero.mpr ne) eq).trans
    ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)))

/-- Diagonal subpairing of size at least the claimed lower bound. -/
def High (d : ℕ) (w : Point ι → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f g : J → Point ι → K),
    2^d ≤ Fintype.card J ∧
    (∀ j, Poly d (f j)) ∧ (∀ j, Poly d (g j)) ∧
    (∀ j, avg w (f j * g j) ≠ 0) ∧
    (∀ i j, i ≠ j → avg w (f i * g j) = 0)

theorem cut_pair (i : ι) (b : Bool) :
    avg w ((cyl {(i,b)} * f) * (cyl {(i,b)} * g)) =
      avg (cut w i b) (f*g) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i = b <;> simp [cut,cyl_single,h]

theorem cut_cross (i : ι) {a b : Bool} (h : a ≠ b) :
    avg w ((cyl {(i,a)} * f) * (cyl {(i,b)} * g)) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases e : x i = a <;> simp [cyl_single, e, h]

theorem split (h : ¬High (d+1) w) (i : ι) : ∃ b, ¬High d (cut w i b) := by
  by_contra no
  have high (b : Bool) : High d (cut w i b) := by
    by_contra hh
    exact no ⟨b,hh⟩
  obtain ⟨J, jft, f, g, sizeJ, hf, hg, fg, fg'⟩ := high true
  obtain ⟨L, lft, p, q, sizeL, hp, hq, pq, pq'⟩ := high false
  let mix (a : J → Point ι → K) (b : L → Point ι → K) : J ⊕ L → Point ι → K :=
    Sum.elim (fun j => cyl {(i,true)} * a j) (fun l => cyl {(i,false)} * b l)
  have pol {u : Point ι → K} (hu : Poly d u) (b : Bool) :
      Poly (d+1) (cyl {(i,b)} * u) := by
    rw [Nat.add_comm]
    exact (Poly.basic _ (by simp : ({(i,b)} : Finset (ι × Bool)).card ≤ 1)).mul hu
  apply h
  refine ⟨J ⊕ L, inferInstance, mix f p, mix g q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, pow_succ, Nat.mul_two]
    exact Nat.add_le_add sizeJ sizeL
  · rintro (j|l)
    · exact pol (hf j) true
    · exact pol (hp l) false
  · rintro (j|l)
    · exact pol (hg j) true
    · exact pol (hq l) false
  · rintro (j|l)
    · simpa only [mix, Sum.elim_inl, cut_pair] using fg j
    · simpa only [mix, Sum.elim_inr, cut_pair] using pq l
  · rintro (a|a) (b|b) ne
    · simpa only [mix, Sum.elim_inl, cut_pair] using fg' a b (by simpa using ne)
    · exact cut_cross i (by decide : true ≠ false)
    · exact cut_cross i (by decide : false ≠ true)
    · simpa only [mix, Sum.elim_inr, cut_pair] using pq' a b (by simpa using ne)

theorem supp_cut_card (w : Point ι → K) (i : ι) (b : Bool) :
    (supp (cut w i b)).card ≤ (supp w).card := by
  rw [supp_cut]
  exact Finset.card_filter_le _ _

theorem tiny_zero (h : (supp w).card < 2^0) : w = 0 := by
  ext x
  by_contra ne
  have p := Finset.card_pos.mpr (show (supp w).Nonempty from ⟨x,(mem_supp _ _).2 ne⟩)
  exact (Nat.not_le_of_lt (show (supp w).card < 1 from h)) (Nat.succ_le_of_lt p)

/-- The sparse pieces are supported on their prescribed sides and
agree pointwise wherever two of those sides meet. -/
theorem compatible (b : ι → Bool) (z : ι → Point ι → K)
    (hz : ∀ i, Agree (2*d) (cut w i (b i)) (z i))
    (hc : ∀ i, (supp (z i)).card < 2^d) :
    (∀ i, cut (z i) i (b i) = z i) ∧
    (∀ i j, cut (z i) j (b j) = cut (z j) i (b i)) := by
  by_cases hd : d = 0
  · have h0 (i : ι) : z i = 0 := tiny_zero (hd ▸ hc i)
    constructor
    · intro i
      rw [h0]
      ext
      simp [cut]
    · intro i j
      rw [h0,h0]
      ext
      simp [cut]
  have rest (i j : ι) : Agree d (cut (cut w i (b i)) j (b j)) (cut (z i) j (b j)) :=
    ((hz i).mono (show d+1 ≤ 2*d by omega)).cut _ _
  constructor
  · intro i
    apply sparse_unique (d := d)
    · intro f hf
      have cut_same : cut (cut w i (b i)) i (b i) = cut w i (b i) := by
        ext x
        by_cases h : x i = b i <;> simp [cut,h]
      rw [← rest i i _ hf, cut_same]
      exact hz i _ (hf.mono (by omega))
    · rw [pow_succ, Nat.mul_two]
      exact Nat.add_lt_add (lt_of_le_of_lt (supp_cut_card _ _ _) (hc i)) (hc i)
  · intro i j
    apply sparse_unique (d := d)
    · intro f hf
      have commute : cut (cut w i (b i)) j (b j) = cut (cut w j (b j)) i (b i) := by
        ext x
        by_cases h : x i = b i <;> simp [cut,h]
      rw [← rest i j _ hf, ← rest j i _ hf, commute]
    · rw [pow_succ, Nat.mul_two]
      exact Nat.add_lt_add (lt_of_le_of_lt (supp_cut_card _ _ _) (hc i))
        (lt_of_le_of_lt (supp_cut_card _ _ _) (hc j))

theorem glue (w : Point ι → K) (b : ι → Bool) (z : ι → Point ι → K)
    (hs : ∀ i, cut (z i) i (b i) = z i)
    (hij : ∀ i j, cut (z i) j (b j) = cut (z j) i (b i)) :
    ∃ v, avg w 1 = avg v 1 ∧ ∀ i, cut v i (b i) = z i := by
  have pointwise (x : Point ι) : ∃ a : K, ∀ i, x i = b i → a = z i x := by
    by_cases ex : ∃ i, x i = b i
    · obtain ⟨i,hi⟩ := ex
      exact ⟨z i x,fun j hj => by simpa [cut,hi,hj] using congrFun (hij i j) x⟩
    · exact ⟨0,fun i hi => False.elim (ex ⟨i,hi⟩)⟩
  let u (x : Point ι) := Classical.choose (pointwise x)
  let o : Point ι := fun i => !(b i)
  let c : K := avg w 1 - avg u 1
  let v : Point ι → K := fun x => u x + if x = o then c else 0
  refine ⟨v, ?_, ?_⟩
  · simp [avg, v, Finset.sum_add_distrib, c]
  · intro i
    ext x
    by_cases hi : x i = b i
    · have hxo : x ≠ o := by
        intro heq
        have aux := congrFun heq i
        simp [hi,o] at aux
      simpa [cut,hi,v,hxo,u] using Classical.choose_spec (pointwise x) i hi
    · have h := congrFun (hs i) x
      simpa [cut,hi] using h

theorem lower_agreement (b : ι → Bool) (mass : avg w 1 = avg v 1)
    (h : ∀ i, Agree d (cut w i (b i)) (cut v i (b i))) : Agree (d+1) w v := by
  apply Agree.of_cyl
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using mass
  | @insert l s hl ih =>
    intro size
    rw [Finset.card_insert_of_notMem hl] at size
    have hs : s.card ≤ d := by omega
    have side : avg w (cyl {(l.1,b l.1)} * cyl s) =
        avg v (cyl {(l.1,b l.1)} * cyl s) := by
      rw [← avg_cut, ← avg_cut]
      exact h l.1 _ (Poly.basic s hs)
    rw [← Finset.singleton_union, cyl_union]
    by_cases he : l.2 = b l.1
    · simpa only [← he, Prod.mk.eta] using side
    · have eq : (cyl {l} * cyl s : Point ι → K) =
          cyl s - cyl {(l.1,b l.1)} * cyl s := by
        ext x
        obtain ⟨i,a⟩ := l
        simp only [Pi.mul_apply, Pi.sub_apply, cyl_single] at *
        cases a <;> cases eb : b i <;> cases ex : x i <;> simp_all
      rw [eq, avg_sub, avg_sub, side, ih (by omega)]

def Interp (d : ℕ) (v : Point ι → K) : Prop :=
  ∀ g : Point ι → K, ∃ f, Poly d f ∧ ∀ x ∈ supp v, f x = g x

/-- Degree-d interpolation on the union of the sparse pieces, with one
possible extra point at the omitted corner. -/
theorem glue_interp (b : ι → Bool)
    (small : ∀ i, (supp (cut v i (b i))).card < 2^d)
    (interp : ∀ i, Interp (d-1) (cut v i (b i))) : Interp d v := by
  intro g
  let o : Point ι := fun i => !(b i)
  have piece (x : Point ι) : ∃ f, Poly d f ∧ ∀ y ∈ supp v,
      f y = if y = x then g x - g o else 0 := by
    by_cases hx : x ∈ supp v
    · by_cases ho : x = o
      · exact ⟨0, Poly.zero,fun y _ => by simp [ho]⟩
      have ex : ∃ i, x i = b i := by
        by_contra no
        apply ho
        ext i
        exact Bool.eq_not_iff.mpr (fun h => no ⟨i,h⟩)
      obtain ⟨i,hi⟩ := ex
      have hd : 0 < d := by
        by_contra neg
        have h0 := tiny_zero (show (supp (cut v i (b i))).card < 2^0 by
          simpa [show d = 0 by omega] using small i)
        exact (mem_supp _ _).1 hx (by simpa [cut,hi] using congrFun h0 x)
      obtain ⟨p,hp,hpi⟩ := interp i (fun y => if y = x then g x - g o else 0)
      refine ⟨cyl {(i,b i)} * p, ?_, ?_⟩
      · have hh := (Poly.basic {(i,b i)} (by simp :
            ({(i,b i)} : Finset (ι × Bool)).card ≤ 1)).mul hp
        exact hh.mono (by omega)
      · intro y hy
        by_cases e : y i = b i
        · have hy' : y ∈ supp (cut v i (b i)) := by rw [supp_cut]; exact mem_filter.mpr ⟨hy,e⟩
          simpa [cyl_single,e] using hpi y hy'
        · have ne : y ≠ x := by intro eq; exact e (eq ▸ hi)
          simp [cyl_single,e,ne]
    · exact ⟨0, Poly.zero,fun y hy => by
        have ne : y ≠ x := fun eq => hx (eq ▸ hy)
        simp [ne]⟩
  let p := fun x => Classical.choose (piece x)
  have hp (x : Point ι) := Classical.choose_spec (piece x)
  refine ⟨(fun _ => g o * 1) + (fun y => ∑ x ∈ supp v, p x y), ?_, ?_⟩
  · exact (Poly.one.scale (g o)).add (Poly.sum _ _ (fun x _ => (hp x).1))
  · intro y hy
    have eq : ∀ x ∈ supp v, p x y = if y = x then g x - g o else 0 :=
      fun x _ => (hp x).2 y hy
    simp only [Pi.add_apply, Finset.sum_congr rfl eq, Finset.sum_ite_eq, if_pos hy]
    ring

theorem card_from_interp (h : ¬ High (d+1) w) (ag : Agree (2*d+1) w v)
    (iv : Interp d v) : (supp v).card < 2^(d+1) := by
  by_contra too_many
  let J := ↥(supp v)
  let p (j : J) := Classical.choose (iv fun y => if y = j.val then 1 else 0)
  have hp (j : J) : Poly d (p j) ∧ ∀ x ∈ supp v, p j x = if x = j.val then 1 else 0 :=
    Classical.choose_spec (iv fun y => if y = j.val then 1 else 0)
  have hpair (i j : J) : avg w (p i * p j) = if i = j then v i.val else 0 := by
    rw [ag _ (((hp i).1.mul (hp j).1).mono (by omega))]
    unfold avg
    rw [Finset.sum_eq_single_of_mem i.val (mem_univ _)]
    · by_cases eq : i = j
      · subst j
        simp [(hp i).2 i.val i.property]
      · have ne : i.val ≠ j.val := fun e => eq (Subtype.ext e)
        simp [(hp i).2 i.val i.property, (hp j).2 i.val i.property, ne, eq]
    · intro x _ ne
      by_cases hx : x ∈ supp v
      · simp [(hp i).2 x hx,ne]
      · have he : v x = 0 := by simpa using hx
        simp [he]
  apply h
  refine ⟨J, inferInstance, p, p, ?_, fun i => (hp i).1.mono (by omega),
    fun i => (hp i).1.mono (by omega), ?_, ?_⟩
  · simpa only [J,Fintype.card_coe] using Nat.le_of_not_gt too_many
  · intro i
    rw [hpair,if_pos rfl]
    exact (mem_supp _ _).1 i.property
  · intro i j ne
    rw [hpair,if_neg ne]

theorem central_lower (d : ℕ) : 2^d ≤ Nat.centralBinom d := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    calc
      _ = 2 * (d+1) * 2^d := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

/-- A discrepancy at a top cylinder gives a diagonal minor indexed by
all choices of half its literals. Interpolate on the left to remove
the contribution from the already reconstructed points. -/
theorem last_degree (h : ¬High (d+1) w) (ag : Agree (2*d+1) w v)
    (iv : Interp d v) : Agree (2*(d+1)) w v := by
  apply Agree.of_cyl
  intro s hs
  by_cases sm : s.card ≤ 2*d+1
  · exact ag _ (Poly.basic _ sm)
  have size : s.card = 2*(d+1) := by omega
  by_contra ne
  let J := ↥(s.powersetCard (d+1))
  have sub (i : J) : i.val ⊆ s := (Finset.mem_powersetCard.mp i.property).1
  have len (i : J) : i.val.card = d+1 := (Finset.mem_powersetCard.mp i.property).2
  let p (i : J) := Classical.choose (iv (cyl i.val))
  have hp (i : J) : Poly d (p i) ∧ ∀ x ∈ supp v, p i x = cyl i.val x :=
    Classical.choose_spec (iv (cyl i.val))
  let left (i : J) : Point ι → K := cyl i.val - p i
  let right (i : J) : Point ι → K := cyl (s \ i.val)
  have hr (i : J) : Poly (d+1) (right i) := by
    apply Poly.basic
    rw [Finset.card_sdiff_of_subset (sub i),size,len]
    omega
  have pairing (i j : J) :
      avg w (left i * right j) = avg w (cyl (i.val ∪ s \ j.val)) -
        avg v (cyl (i.val ∪ s \ j.val)) := by
    have z : avg v (left i * right j) = 0 := by
      apply avg_eq_zero
      intro x hx
      simp [left, (hp i).2 x hx]
    have lo := ag _ (((hp i).1.mul (hr j)).mono (show d+(d+1) ≤ 2*d+1 by omega))
    unfold left at *
    rw [sub_mul,avg_sub] at z
    rw [sub_mul,avg_sub,lo,← sub_eq_zero.mp z, cyl_union]
  apply h
  refine ⟨J,inferInstance,left,right,?_,?_,hr,?_,?_⟩
  · change 2^(d+1) ≤ Fintype.card ↥(s.powersetCard (d+1))
    rw [Fintype.card_coe,Finset.card_powersetCard,size,← Nat.centralBinom_eq_two_mul_choose]
    exact central_lower _
  · intro i
    exact (Poly.basic _ (len i).le).sub ((hp i).1.mono (by omega))
  · intro i
    have union : i.val ∪ s \ i.val = s := by
      ext a
      simp only [mem_union,mem_sdiff]
      by_cases e : a ∈ i.val
      · exact iff_of_true (Or.inl e) (sub i e)
      · simp [e]
    rw [pairing,union]
    exact sub_ne_zero.mpr ne
  · intro i j ij
    have strict : i.val ∪ s \ j.val ⊂ s := by
      refine ⟨Finset.union_subset (sub i) Finset.sdiff_subset, ?_⟩
      intro sup
      have hji : j.val ⊆ i.val := by
        intro a ha
        rcases mem_union.mp (sup (sub j ha)) with hi|hj
        · exact hi
        · exact False.elim ((mem_sdiff.mp hj).2 ha)
      exact ij (Subtype.ext (Finset.eq_of_subset_of_card_le hji
        (by rw [len,len])).symm)
    have sz := Finset.card_lt_card strict
    rw [pairing, ag _ (Poly.basic _ (by omega)), sub_self]

/-- Below the diagonal-minor threshold, the moments through degree 2d
have a sparse representative which already interpolates in degree d-1. -/
theorem reconstruct (h : ¬High d w) :
    ∃ v, Agree (2*d) w v ∧ (supp v).card < 2^d ∧ Interp (d-1) v := by
  induction d generalizing w with
  | zero =>
    have hz : avg w 1 = 0 := by
      by_contra ne
      apply h
      refine ⟨Unit,inferInstance, fun _ => 1,fun _ => 1,by simp,
        fun _ => Poly.one,fun _ => Poly.one,fun _ => by simpa using ne,?_⟩
      intro i j ij
      exact False.elim (ij (Subsingleton.elim _ _))
    refine ⟨0, ?_, by simp [supp], ?_⟩
    · apply Agree.of_cyl
      intro s hs
      have se : s = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [se,cyl_empty,hz]
      simp [avg]
    · exact fun g => ⟨0, Poly.zero, fun x hx => False.elim (by simp at hx)⟩
  | succ d ih =>
    let b (i : ι) := Classical.choose (split h i)
    have restricted (i : ι) := ih (Classical.choose_spec (split h i))
    let z (i : ι) := Classical.choose (restricted i)
    have hz (i : ι) : Agree (2*d) (cut w i (b i)) (z i) ∧
        (supp (z i)).card < 2^d ∧ Interp (d-1) (z i) :=
      Classical.choose_spec (restricted i)
    obtain ⟨sides,overlap⟩ := compatible b z (fun i => (hz i).1) (fun i => (hz i).2.1)
    obtain ⟨v,mass,hv⟩ := glue w b z sides overlap
    have low : Agree (2*d+1) w v := lower_agreement b mass
      (fun i => by rw [hv i]; exact (hz i).1)
    have inter : Interp d v := glue_interp b
      (fun i => by rw [hv i]; exact (hz i).2.1)
      (fun i => by rw [hv i]; exact (hz i).2.2)
    exact ⟨v,last_degree h low inter,card_from_interp h low inter,inter⟩

theorem unique_reconstruction (h : ¬High d w) :
    ∃! v, Agree (2*d) w v ∧ (supp v).card < 2^d := by
  obtain ⟨v,ag,small,_⟩ := reconstruct h
  refine ⟨v, ⟨ag,small⟩, ?_⟩
  rintro u ⟨agree,less⟩
  apply sparse_unique (d := d)
  · intro f hf
    rw [← agree _ (hf.mono (by omega)), ← ag _ (hf.mono (by omega))]
  · rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add less small

end
end Moments16

namespace Moments16
open Finset
open scoped Classical
noncomputable section
variable {ι K : Type} [Field K]
variable {d e : ℕ} {f g w v : Point ι → K}

abbrev Labels (ι : Type) (d : ℕ) := {s : Finset ι // s.card ≤ d}

def mono (s : Finset ι) : Point ι → K := cyl (s.image fun i => (i,true))

theorem mono_poly {s : Finset ι} (h : s.card ≤ d) : Poly d (mono s : Point ι → K) :=
  Poly.basic _ (card_image_le.trans h)

theorem mono_union (s t : Finset ι) : (mono (s ∪ t) : Point ι → K) = mono s * mono t := by
  simp only [mono,Finset.image_union,cyl_union]

theorem mono_insert (i : ι) (s : Finset ι) :
    (mono (insert i s) : Point ι → K) = cyl {(i,true)} * mono s := by
  rw [← Finset.singleton_union,mono_union]
  simp [mono]

variable [Fintype ι]
def Rep (d : ℕ) (f : Point ι → K) : Prop :=
  ∃ a : Labels ι d → K, ∀ x, f x = ∑ j, a j * mono j.val x

theorem Rep.basic (s : Finset ι) (hs : s.card ≤ d) : Rep d (mono s : Point ι → K) := by
  refine ⟨fun j => if j = ⟨s,hs⟩ then 1 else 0, fun x => ?_⟩
  simp [ite_mul]

theorem Rep.scale (hf : Rep d f) (a : K) : Rep d (fun x => a * f x) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨fun j => a * c j, fun x => by simp [hc x, Finset.mul_sum,mul_assoc]⟩

theorem Rep.add (hf : Rep d f) (hg : Rep d g) : Rep d (f+g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun j => a j + b j, fun x => by simp [ha x,hb x,add_mul, Finset.sum_add_distrib]⟩

theorem Rep.sub (hf : Rep d f) (hg : Rep d g) : Rep d (f-g) := by
  simpa [sub_eq_add_neg, Pi.neg_def] using hf.add (hg.scale (-1))

theorem Rep.sum {J : Type} [Fintype J] (F : J → Point ι → K)
    (h : ∀ i, Rep d (F i)) : Rep d (fun x => ∑ i, F i x) := by
  let c (i : J) := Classical.choose (h i)
  have eq (i : J) (x : Point ι) : F i x = ∑ j, c i j * mono j.val x :=
    Classical.choose_spec (h i) x
  refine ⟨fun j => ∑ i, c i j, fun x => ?_⟩
  simp only [eq,Finset.sum_mul]
  exact Finset.sum_comm

theorem Rep.extend (hf : Rep d f) (i : ι) (b : Bool) :
    Rep (d+1) (cyl {(i,b)} * f) := by
  obtain ⟨a,ha⟩ := hf
  have lit (s : Labels ι d) : Rep (d+1) (cyl {(i,b)} * mono s.val : Point ι → K) := by
    have pos := Rep.basic (K := K) (insert i s.val)
      ((Finset.card_insert_le i _).trans (Nat.add_le_add_right s.property 1))
    rw [mono_insert] at pos
    cases b
    · convert (Rep.basic s.val (s.property.trans (Nat.le_succ d))).sub pos using 1
      ext x
      cases h : x i <;> simp [h,cyl_single]
    · exact pos
  let F (s : Labels ι d) (x : Point ι) := a s * (cyl {(i,b)} * mono s.val : Point ι → K) x
  convert Rep.sum F (fun s => (lit s).scale (a s)) using 1
  ext x
  simp [ha x,F,Finset.mul_sum,mul_left_comm]

theorem Rep.of_cyl (s : Finset (ι × Bool)) (hs : s.card ≤ d) :
    Rep d (cyl s : Point ι → K) := by
  induction s using Finset.induction_on generalizing d with
  | empty => simpa [mono] using Rep.basic (K := K) (∅ : Finset ι) (by simp : (∅ : Finset ι).card ≤ d)
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs
    obtain ⟨i,b⟩ := l
    cases d with
    | zero => omega
    | succ d =>
      rw [← Finset.singleton_union,cyl_union]
      exact (ih (by omega : s.card ≤ d)).extend i b

theorem Poly.rep (hf : Poly d f) : Rep d f := by
  induction hf with
  | basic s hs => exact Rep.of_cyl s hs
  | add _ _ i j => exact i.add j
  | scale a _ i => exact i.scale a

theorem agree_of_mono
    (h : ∀ s : Finset ι, s.card ≤ d → avg w (mono s) = avg v (mono s)) : Agree d w v := by
  intro f hf
  obtain ⟨a,ha⟩ := hf.rep
  have calcSum (z : Point ι → K) : avg z f = ∑ j, a j * avg z (mono j.val) := by
    simp only [avg,ha,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [calcSum,calcSum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h _ j.property])

/-- Any table of squarefree moments can be completed by signed weights
on the full cube. No positivity or field extensions are assumed. -/
theorem complete_table (y : Finset ι → K) :
    ∃ w : Point ι → K, ∀ s, avg w (mono s) = y s := by
  let M : Matrix (Finset ι) (Point ι) K := fun s x => mono s x
  have act (v : Point ι → K) (s : Finset ι) : M.mulVecLin v s = avg v (mono s) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, avg]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have inj : Function.Injective M.mulVecLin := by
    intro u v h
    let t := Fintype.card ι
    have eq : Agree t u v := agree_of_mono fun s _ => by rw [← act,← act,h]
    ext x
    let S := Finset.univ.image (fun i => (i,x i))
    have hs : S.card ≤ t := Finset.card_image_le.trans (Finset.card_univ.le)
    have delta (z : Point ι → K) : avg z (cyl S) = z x := by
      unfold avg
      rw [Finset.sum_eq_single_of_mem x (mem_univ _)]
      · simp [cyl,S]
      · intro a _ ne
        have bad : ¬∀ i, a i = x i := fun e => ne (funext e)
        simp [cyl,S,bad]
    rw [←delta u,←delta v]
    exact eq _ (Poly.basic S hs)
  have dims : Module.finrank K (Point ι → K) = Module.finrank K (Finset ι → K) := by
    simp [Point]
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj y
  exact ⟨z,fun s => by rw [←act,hz]⟩

/-- The order-d matrix of the original moment table. -/
def moment (d : ℕ) (y : Finset ι → K) : Matrix (Labels ι d) (Labels ι d) K :=
  fun i j => y (i.val ∪ j.val)

def table (w : Point ι → K) (s : Finset ι) := avg w (mono s)

theorem moment_eq_of_agree {y : Finset ι → K}
    (h : ∀ s : Finset ι, s.card ≤ 2*d → y s = table v s) :
    moment d y = moment d (table v) := by
  ext a b
  exact h _ ((Finset.card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add a.property b.property))

theorem rank_le_supp (d : ℕ) (v : Point ι → K) :
    (moment d (table v)).rank ≤ (supp v).card := by
  let E : Matrix (Labels ι d) ↥(supp v) K := fun i x => mono i.val x.val
  let D : Matrix ↥(supp v) (Labels ι d) K := fun x i => v x.val * mono i.val x.val
  have eq : moment d (table v) = E * D := by
    ext i j
    rw [Matrix.mul_apply]
    unfold moment table
    rw [mono_union]
    let f : Point ι → K := fun x => v x * (mono i.val x * mono j.val x)
    change (∑ x, f x) = _
    have proj : (∑ x ∈ supp v, f x) = ∑ x, f x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have ne : v x = 0 := by simpa using hx
      simp [f,ne]
    rw [← proj, ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f,E,D]
    ring
  rw [eq]
  have ub := (Matrix.rank_mul_le_left E D).trans (Matrix.rank_le_card_width E)
  simpa only [Fintype.card_coe] using ub

theorem compress_rank {J : Type} [Fintype J] (F G : J → Point ι → K)
    (hf : ∀ i, Poly d (F i)) (hg : ∀ i, Poly d (G i))
    (diag : ∀ i, avg w (F i * G i) ≠ 0)
    (off : ∀ i j, i ≠ j → avg w (F i * G j) = 0) :
    Fintype.card J ≤ (moment d (table w)).rank := by
  let a : Matrix J (Labels ι d) K := fun i => Classical.choose (hf i).rep
  let b : Matrix (Labels ι d) J K := fun s j => Classical.choose (hg j).rep s
  have ha (i : J) (x : Point ι) : F i x = ∑ s, a i s * mono s.val x :=
    Classical.choose_spec (hf i).rep x
  have hb (j : J) (x : Point ι) : G j x = ∑ t, b t j * mono t.val x :=
    Classical.choose_spec (hg j).rep x
  let M := moment d (table w)
  let v (i : J) := avg w (F i * G i)
  have entry (i j : J) : (a * M * b) i j = avg w (F i * G j) := by
    rw [Matrix.mul_apply]
    simp only [avg, Matrix.mul_apply, M, moment, table, mono_union, Pi.mul_apply,
      ha, hb, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have prod : a * M * b = Matrix.diagonal v := by
    ext i j
    rw [entry, Matrix.diagonal_apply]
    by_cases eq : i = j
    · subst j
      simp [v]
    · rw [if_neg eq,off i j eq]
  have bound := (Matrix.rank_mul_le_left (a * M) b).trans (Matrix.rank_mul_le_right a M)
  rw [prod,Matrix.rank_diagonal] at bound
  simpa [v,diag] using bound

theorem rank_from_interp (iv : Interp d v) :
    (moment d (table v)).rank = (supp v).card := by
  let J := ↥(supp v)
  let p (j : J) := Classical.choose (iv fun y => if y = j.val then 1 else 0)
  have hp (j : J) : Poly d (p j) ∧ ∀ x ∈ supp v, p j x = if x = j.val then 1 else 0 :=
    Classical.choose_spec (iv fun y => if y = j.val then 1 else 0)
  have pair (i j : J) : avg v (p i * p j) = if i = j then v i.val else 0 := by
    unfold avg
    rw [Finset.sum_eq_single_of_mem i.val (mem_univ _)]
    · by_cases eq : i = j
      · subst j
        simp [(hp i).2 i.val i.property]
      · have ne : i.val ≠ j.val := fun e => eq (Subtype.ext e)
        simp [(hp i).2 i.val i.property, (hp j).2 i.val i.property, ne, eq]
    · intro x _ ne
      by_cases hx : x ∈ supp v
      · simp [(hp i).2 x hx,ne]
      · have he : v x = 0 := by simpa using hx
        simp [he]
  refine le_antisymm (rank_le_supp d v) ?_
  rw [← Fintype.card_coe]
  apply compress_rank p p (fun j => (hp j).1) (fun j => (hp j).1)
  · intro i
    rw [pair,if_pos rfl]
    exact (mem_supp _ _).1 i.property
  · intro i j ne
    rw [pair,if_neg ne]

theorem low_of_rank (h : (moment d (table w)).rank < 2^d) : ¬High d w := by
  rintro ⟨J,_,f,g,n,hf,hg,diag,off⟩
  exact (Nat.not_le_of_lt h) (n.trans (compress_rank f g hf hg diag off))

/-- Theorem 1.1 for an arbitrary input table. Values at degrees
above 2*d play no role. The representation is unique in the stated
support range, and the actual rank agrees with the last truncation. -/
theorem moment_reconstruction (d : ℕ) (y : Finset ι → K)
    (h : (moment d y).rank < 2^d) :
    ∃! v : Point ι → K,
      (∀ s : Finset ι, s.card ≤ 2*d → y s = table v s) ∧
      (supp v).card = (moment d y).rank ∧
      (moment (d-1) y).rank = (moment d y).rank ∧
      Interp (d-1) v := by
  obtain ⟨w,hw⟩ := complete_table y
  have eq : table w = y := funext hw
  have small : (moment d (table w)).rank < 2^d := by rw [eq]; exact h
  obtain ⟨v,agree,card,inter⟩ := reconstruct (low_of_rank small)
  have hy (s : Finset ι) (hs : s.card ≤ 2*d) : y s = table v s :=
    (hw s).symm.trans (agree _ (mono_poly hs))
  have id : (moment d y).rank = (supp v).card := by
    rw [moment_eq_of_agree hy]
    exact rank_from_interp (fun g => by
      obtain ⟨p,hp,e⟩ := inter g
      exact ⟨p,hp.mono (by omega),e⟩)
  have prev : (moment (d-1) y).rank = (moment d y).rank := by
    rw [id, moment_eq_of_agree (v := v) (fun s hs => hy s (by omega))]
    exact rank_from_interp inter
  refine ⟨v, ⟨hy,id.symm,prev,inter⟩, ?_⟩
  rintro u ⟨hu,cu,_,_⟩
  apply sparse_unique (d := d)
  · apply agree_of_mono
    intro s hs
    exact (hu s (by omega)).symm.trans (hy s (by omega))
  · rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add (cu.trans_lt h) card

theorem rank_of_sparse (small : (supp w).card < 2^d) :
    (moment d (table w)).rank = (supp w).card ∧
    (moment (d-1) (table w)).rank = (supp w).card ∧ Interp (d-1) w := by
  have h := lt_of_le_of_lt (rank_le_supp d w) small
  obtain ⟨v,⟨agree,card,prev,iv⟩,_⟩ := moment_reconstruction d (table w) h
  have eq : w = v := by
    apply sparse_unique (d := d)
    · exact agree_of_mono fun s hs => agree s (by omega)
    · rw [pow_succ,Nat.mul_two]
      exact Nat.add_lt_add small (card.trans_lt h)
  subst v
  exact ⟨card.symm,prev.trans card.symm,iv⟩

/-- Testing the localizing equations with multipliers of degree at
most d-1 forces them individually at every recovered point. -/
theorem constraint_test (hd : 1 ≤ d) (ag : Agree (2*d) w v)
    (iv : Interp (d-1) v) (hg : Poly 2 g) :
    (∀ s : Finset ι, s.card ≤ d-1 → avg w (g * mono s) = 0) ↔
    (∀ x ∈ supp v, g x = 0) := by
  have transfer (p : Point ι → K) (hp : Poly (d-1) p) :
      avg w (g*p) = avg v (g*p) := ag _ ((hg.mul hp).mono (by omega))
  constructor
  · intro test x hx
    obtain ⟨p,hp,values⟩ := iv (fun y => if y = x then 1 else 0)
    obtain ⟨a,ha⟩ := hp.rep
    have gzero : avg w (g*p) = 0 := by
      have aux : avg w (g*p) = ∑ j, a j * avg w (g * mono j.val) := by
        simp only [avg,Pi.mul_apply,ha,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro y _
        ring
      rw [aux]
      exact Finset.sum_eq_zero fun j _ => by rw [test _ j.property,mul_zero]
    rw [transfer p hp] at gzero
    unfold avg at gzero
    rw [Finset.sum_eq_single_of_mem x (mem_univ _)] at gzero
    · have nonzero := (mem_supp _ _).1 hx
      simpa [values x hx,nonzero] using gzero
    · intro y _ ne
      by_cases hy : y ∈ supp v
      · simp [values y hy,ne]
      · have he : v y = 0 := by simpa using hy
        simp [he]
  · intro all s hs
    rw [transfer _ (mono_poly hs)]
    exact avg_eq_zero fun x hx => by simp [all x hx]

/-- No additional interpolation or rank hypothesis is needed for
uniqueness among the sparse representations. -/
theorem unique_sparse_table (d : ℕ) (y : Finset ι → K)
    (h : (moment d y).rank < 2^d) :
    ∃! v : Point ι → K,
      (∀ s : Finset ι, s.card ≤ 2*d → y s = table v s) ∧ (supp v).card < 2^d := by
  obtain ⟨v,⟨agree,card,_,_⟩,_⟩ := moment_reconstruction d y h
  refine ⟨v, ⟨agree,card.trans_lt h⟩, ?_⟩
  rintro u ⟨hu,cu⟩
  apply sparse_unique (d := d)
  · exact agree_of_mono (fun s hs => (hu s (by omega)).symm.trans (agree s (by omega)))
  · rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add cu (card.trans_lt h)

/-- The localized rank-r condition is equivalent to the existence
of exactly one r-point representing weight supported on solutions.
Here w can be any signed completion of the input moments. -/
theorem solutions_iff (hd : 1 ≤ d) (r : ℕ) (hr : r < 2^d)
    (Q : Set (Point ι → K)) (quadratic : ∀ g ∈ Q, Poly 2 g) :
    ((moment d (table w)).rank = r ∧
     ∀ g ∈ Q, ∀ s : Finset ι, s.card ≤ d-1 → avg w (g * mono s) = 0) ↔
    ∃! v : Point ι → K, Agree (2*d) w v ∧ (supp v).card = r ∧
      ∀ x ∈ supp v, ∀ g ∈ Q, g x = 0 := by
  constructor
  · rintro ⟨hw,test⟩
    obtain ⟨v,ag,small,iv⟩ := reconstruct (low_of_rank (hw.trans_lt hr))
    have eq : moment d (table w) = moment d (table v) :=
      moment_eq_of_agree (fun _ hs => ag _ (mono_poly hs))
    have card : (supp v).card = r := by
      rw [← (rank_of_sparse small).1,← eq,hw]
    refine ⟨v, ⟨ag,card,fun x hx g hg =>
      (constraint_test hd ag iv (quadratic g hg)).mp (test g hg) x hx⟩, ?_⟩
    rintro u ⟨hu,cu,_⟩
    apply sparse_unique (d := d)
    · intro f hf
      rw [← hu _ (hf.mono (by omega)), ← ag _ (hf.mono (by omega))]
    · rw [pow_succ,Nat.mul_two]
      exact Nat.add_lt_add (cu.trans_lt hr) small
  · rintro ⟨v,⟨ag,card,solves⟩,_⟩
    have eq : moment d (table w) = moment d (table v) :=
      moment_eq_of_agree (fun _ hs => ag _ (mono_poly hs))
    obtain ⟨rank,_,iv⟩ := rank_of_sparse (card.trans_lt hr)
    refine ⟨by rw [eq,rank,card], ?_⟩
    intro g hg
    exact (constraint_test hd ag iv (quadratic g hg)).mpr fun x hx => solves x hx g hg

end
end Moments16

/-!
# Steps in the sharper Boolean rank argument

The preceding proof covers the full threshold for equality with the
principal truncation. Here we verify several steps of the higher threshold in
Theorem 3.1. They include the final odd degree, localized equations given
a representation, the cost of a radical direction, the rank inequality
for the assembly, and two properties of the coordinate operators. This
part does not give the full induction in Theorem 3.1.
-/
namespace Moments16
open Finset
open scoped Classical
noncomputable section

variable {ι K : Type} [Field K] [Fintype ι]
variable {d : ℕ} {v w g : Point ι → K}

/-- The extension to degree 2d+1 does not change the left kernel. -/
def Regular (d : ℕ) (w : Point ι → K) : Prop :=
  ∀ f, Poly d f → (∀ h, Poly d h → avg w (f * h) = 0) →
    ∀ h, Poly (d+1) h → avg w (f * h) = 0

theorem central_sharp (d : ℕ) (hd : 2 ≤ d) :
    2^(d+1)-2 ≤ Nat.centralBinom d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ]
    have h : 2 ≤ Nat.centralBinom n := (show 2 ≤ 2^n from
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans' (by decide)).trans (central_lower n)
    have aux : 2^(n+1) ≤ Nat.centralBinom n + 2 := by omega
    have step : 2^(n+1+1) - 2 ≤ 2 * Nat.centralBinom n + 2 := by
      rw [pow_succ _ (n+1)]
      omega
    calc
      _ ≤ (n+1) * (2 * Nat.centralBinom n + 2) := Nat.mul_le_mul_left _ step
      _ ≤ (n+1) * (2 * Nat.centralBinom n) + 2*n * Nat.centralBinom n := by
        rw [mul_add]
        exact Nat.add_le_add_left (by
          have := Nat.mul_le_mul_left (2*n) h
          omega) _
      _ = _ := by ring

theorem odd_lower (d : ℕ) (hd : 1 ≤ d) :
    2^(d+1)-2 < (2*d+1).choose d := by
  obtain _|d := d
  · omega
  cases d with
  | zero => decide
  | succ n =>
    have h := central_sharp (n+2) (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [Nat.choose_succ_succ]
    exact lt_of_le_of_lt h (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))

/-- If the moments up through degree 2d are represented by this
support, regularity recovers the final odd degree as well. -/
theorem regular_recovers_odd (hd : 1 ≤ d) (reg : Regular d w)
    (ag : Agree (2*d) w v) (small : (supp v).card ≤ 2^(d+1)-2) :
    Agree (2*d+1) w v := by
  apply Agree.of_cyl
  intro s hs
  by_cases lo : s.card ≤ 2*d
  · exact ag _ (Poly.basic _ lo)
  have size : s.card = 2*d+1 := by omega
  by_contra ne
  let J := ↥(s.powersetCard d)
  have sub (i : J) : i.val ⊆ s := (Finset.mem_powersetCard.mp i.property).1
  have len (i : J) : i.val.card = d := (Finset.mem_powersetCard.mp i.property).2
  let X (i : J) : ↥(supp v) → K := fun x => cyl i.val x.val
  have indep : LinearIndependent K X := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    let f : Point ι → K := fun x => ∑ i : J, a i * cyl i.val x
    have hp : Poly d f := Poly.sum _ _ fun i _ => (Poly.basic i.val (len i).le).scale (a i)
    have van (x : Point ι) (hx : x ∈ supp v) : f x = 0 := by
      simpa [X, f, Finset.sum_apply] using congrFun ha ⟨x,hx⟩
    have vzero (h : Point ι → K) : avg v (f*h) = 0 :=
      avg_eq_zero fun x hx => by simp [van x hx]
    have rad (h : Point ι → K) (hh : Poly d h) : avg w (f*h) = 0 := by
      rw [ag _ ((hp.mul hh).mono (by omega)), vzero]
    let t := s \ j.val
    have ht : t.card ≤ d+1 := by
      unfold t
      rw [Finset.card_sdiff_of_subset (sub j),size,len]
      omega
    have expand (z : Point ι → K) :
        avg z (f*cyl t) = ∑ i : J, a i * avg z (cyl (i.val ∪ t)) := by
      simp only [avg, cyl_union, Pi.mul_apply, f, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      ring
    have zero : avg w (f*cyl t) - avg v (f*cyl t) = 0 := by
      rw [reg _ hp rad _ (Poly.basic _ ht), vzero, sub_self]
    rw [expand,expand,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (mem_univ _)] at zero
    · have union : j.val ∪ t = s := by
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset (sub j)
      rw [union, ← mul_sub] at zero
      exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne)
    · intro i _ ij
      have strict : i.val ∪ t ⊂ s := by
        refine ⟨Finset.union_subset (sub i) Finset.sdiff_subset, ?_⟩
        intro sup
        have hji : j.val ⊆ i.val := by
          intro x hx
          rcases mem_union.mp (sup (sub j hx)) with hi|hj
          · exact hi
          · exact False.elim ((mem_sdiff.mp hj).2 hx)
        exact ij (Subtype.ext (Finset.eq_of_subset_of_card_le hji
          (by rw [len,len])).symm)
      have sz := Finset.card_lt_card strict
      rw [ag _ (Poly.basic _ (by omega)), sub_self]
  have bound := indep.fintype_card_le_finrank
  change Fintype.card ↥(s.powersetCard d) ≤ Module.finrank K (↥(supp v) → K) at bound
  rw [Module.finrank_pi, Fintype.card_coe,Fintype.card_coe,Finset.card_powersetCard,size] at bound
  exact (Nat.not_le_of_gt (odd_lower d hd)) (bound.trans small)


/-- In the higher range, use multipliers through degree d. -/
theorem sharp_constraint_test (hd : 2 ≤ d) (ag : Agree (2*d) w v)
    (small : (supp v).card < 2^(d+1)) (hg : Poly 2 g) :
    (∀ s : Finset ι, s.card ≤ d → avg w (g * mono s) = 0) ↔
    (∀ x ∈ supp v, g x = 0) := by
  have iv : Interp d v := (rank_of_sparse small).2.2
  have transfer (p : Point ι → K) (hp : Poly d p) :
      avg w (g*p) = avg v (g*p) := ag _ ((hg.mul hp).mono (by omega))
  constructor
  · intro test x hx
    obtain ⟨p,hp,values⟩ := iv (fun y => if y = x then 1 else 0)
    obtain ⟨a,ha⟩ := hp.rep
    have gzero : avg w (g*p) = 0 := by
      have aux : avg w (g*p) = ∑ j, a j * avg w (g * mono j.val) := by
        simp only [avg,Pi.mul_apply,ha,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro y _
        ring
      rw [aux]
      exact Finset.sum_eq_zero fun j _ => by rw [test _ j.property,mul_zero]
    rw [transfer p hp] at gzero
    unfold avg at gzero
    rw [Finset.sum_eq_single_of_mem x (mem_univ _)] at gzero
    · have nonzero := (mem_supp _ _).1 hx
      simpa [values x hx,nonzero] using gzero
    · intro y _ ne
      by_cases hy : y ∈ supp v
      · simp [values y hy,ne]
      · have he : v y = 0 := by simpa using hy
        simp [he]
  · intro all s hs
    rw [transfer _ (mono_poly hs)]
    exact avg_eq_zero fun x hx => by simp [all x hx]

open Module LinearMap

section Rank
variable {V U W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- Restricting the domain can only decrease the kernel dimension. -/
theorem ker_restrict (f : V →ₗ[K] U) (Z : Submodule K V) :
    finrank K (ker (f.domRestrict Z)) ≤ finrank K (ker f) := by
  rw [(Z.equivSubtypeMap (ker (f.domRestrict Z))).finrank_eq]
  apply Submodule.finrank_mono
  exact Submodule.map_le_iff_le_comap.mpr le_rfl

theorem image_restrict (f : V →ₗ[K] U) (Z : Submodule K V) :
    finrank K (range f) ≤
      finrank K (range (f.domRestrict Z)) + (finrank K V - finrank K Z) := by
  have a := f.finrank_range_add_finrank_ker
  have b := (f.domRestrict Z).finrank_range_add_finrank_ker
  have c := ker_restrict f Z
  omega

theorem image_comp (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    finrank K (range f) ≤ finrank K (range (g.comp f)) + finrank K (ker g) := by
  have same : range (g.domRestrict (range f)) = range (g.comp f) := by
    ext x
    constructor
    · rintro ⟨⟨y,⟨z,rfl⟩⟩,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨⟨f z,⟨z,rfl⟩⟩,rfl⟩
  have a := (g.domRestrict (range f)).finrank_range_add_finrank_ker
  have b := ker_restrict g (range f)
  rw [same] at a
  omega

/-- Restrict both arguments to Z. -/
def block (B : V →ₗ[K] Dual K V) (Z : Submodule K V) : Z →ₗ[K] Dual K Z :=
  Z.subtype.dualMap.comp (B.domRestrict Z)

/-- Each radical direction in a block uses two dimensions of
a nonsingular ambient form. -/
theorem radical_cost (B : V →ₗ[K] Dual K V) (inj : Function.Injective B)
    (Z : Submodule K V) :
    finrank K (range (block B Z)) + 2 * finrank K (ker (block B Z)) ≤ finrank K V := by
  have m := image_comp (B.domRestrict Z) Z.subtype.dualMap
  have hi : Function.Injective (B.domRestrict Z) := inj.comp Z.subtype_injective
  rw [LinearMap.finrank_range_of_inj hi] at m
  have z := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  have a := (block B Z).finrank_range_add_finrank_ker
  change finrank K Z ≤ finrank K (range (block B Z)) + finrank K Z.dualAnnihilator at m
  omega

/-- Restricting both arguments loses at most twice the codimension. -/
theorem block_bound (B : V →ₗ[K] Dual K V) (Z : Submodule K V) :
    finrank K (range B) ≤
      finrank K (range (block B Z)) + 2 * (finrank K V - finrank K Z) := by
  have m := image_comp (B.domRestrict Z) Z.subtype.dualMap
  have z := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  have a := image_restrict B Z
  change finrank K (range (B.domRestrict Z)) ≤
    finrank K (range (block B Z)) + finrank K Z.dualAnnihilator at m
  omega


/-- Rows vanishing on Z contribute in addition to the entire rank
of the block on Z. -/
theorem rank_with_rows (B : V →ₗ[K] Dual K V) (Z : Submodule K V)
    (H : Submodule K (Dual K V)) (rows : H ≤ range B) (van : H ≤ Z.dualAnnihilator) :
    finrank K H + finrank K (range (block B Z)) ≤ finrank K (range B) := by
  let r : ↥(range B) →ₗ[K] Dual K Z := Z.subtype.dualMap.domRestrict (range B)
  have h : H ≤ Submodule.map (range B).subtype (ker r) := by
    unfold r
    rw [ker_domRestrict, Submodule.map_comap_subtype]
    exact le_inf rows van
  have l := Submodule.finrank_mono h
  rw [← ((range B).equivSubtypeMap (ker r)).finrank_eq] at l
  have sub : range (block B Z) ≤ range r := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨B x,⟨x,rfl⟩⟩,rfl⟩
  have u := Submodule.finrank_mono sub
  have a := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(range B)) (V₂ := Dual K Z) r
  omega

/-- The discrepancy vanishes in either argument on L, so restricting
it to L+Z is no stronger than restricting to Z. -/
theorem block_sup (X : V →ₗ[K] Dual K V) (L Z : Submodule K V)
    (left : ∀ u ∈ L, ∀ v, X u v = 0) (right : ∀ u ∈ L, ∀ v, X v u = 0) :
    finrank K (range (block X (L ⊔ Z))) ≤ finrank K (range (block X Z)) := by
  let P := L ⊔ Z
  let p : Z →ₗ[K] P := Submodule.inclusion le_sup_right
  let A := range (block X P)
  let r : A →ₗ[K] Dual K Z := p.dualMap.domRestrict A
  have inj : Function.Injective r := by
    apply (LinearMap.ker_eq_bot (R := K) (R₂ := K) (M := ↥A) (M₂ := Dual K Z) (f := r)).mp
    rw [Submodule.eq_bot_iff]
    intro y hy
    have z : r y = 0 := hy
    obtain ⟨t,ht⟩ := y.property
    apply Subtype.ext
    rw [← ht]
    apply LinearMap.ext
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have bb : X t.val b = 0 := by
      rw [← show (block X P t) (p ⟨b,hb⟩) = X t.val b from rfl, ht]
      exact LinearMap.congr_fun z ⟨b,hb⟩
    change X t.val (a+b) = 0
    rw [map_add,right _ ha,bb,add_zero]
  have sub : range r ≤ range (block X Z) := by
    rintro _ ⟨⟨_,⟨⟨x,hx⟩,rfl⟩⟩,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨b,hb⟩,?_⟩
    apply LinearMap.ext
    intro z
    change X b z.val = X (a+b) z.val
    rw [map_add, LinearMap.add_apply, left _ ha, zero_add]
  rw [← show finrank K (range r) = finrank K A from LinearMap.finrank_range_of_inj inj]
  exact Submodule.finrank_mono sub

/-- Combined rank estimate in the sharp recovery proof. Z is the
kernel of evaluation and L the lower-degree subspace. B and X are the
original and discrepancy forms. The order is written additively, so
the inequality contains no truncated subtraction on its right. -/
theorem assembly (B X : V →ₗ[K] Dual K V) (L Z : Submodule K V)
    (left : ∀ u ∈ L, ∀ v, X u v = 0) (right : ∀ u ∈ L, ∀ v, X v u = 0)
    (old : ∀ u ∈ L, ∀ z ∈ Z, B u z = 0)
    (same : ∀ z ∈ Z, ∀ y ∈ Z, B z y = X z y) :
    finrank K (range (B.domRestrict L)) + finrank K (range X) ≤
      finrank K (range B) + 2 * (finrank K V - finrank K ↥(L ⊔ Z)) := by
  have rows : range (B.domRestrict L) ≤ range B := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  have van : range (B.domRestrict L) ≤ Z.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 (old _ x.property)
  have eq : block B Z = block X Z := by
    apply LinearMap.ext
    intro z
    exact LinearMap.ext (fun y => same _ z.property _ y.property)
  have a := rank_with_rows B Z _ rows van
  rw [eq] at a
  have b := block_bound X (L ⊔ Z)
  have c := block_sup X L Z left right
  omega


/-- Restrict only columns to Z. All rows of the discrepancy X vanish
on L, so the kernel of this restriction on its row space lies in the
annihilator of L+Z. On the row space of B, the same restriction kills
the rows from L. This saves a second codimension term in assembly. -/
theorem assembly_columns (B X : V →ₗ[K] Dual K V) (L Z : Submodule K V)
    (right : ∀ u ∈ L, ∀ v, X v u = 0) (old : ∀ u ∈ L, ∀ z ∈ Z, B u z = 0)
    (same : ∀ v, ∀ z ∈ Z, B v z = X v z) :
    finrank K (range (B.domRestrict L)) + finrank K (range X) ≤
      finrank K (range B) + (finrank K V - finrank K ↥(L ⊔ Z)) := by
  let b := Z.subtype.dualMap.domRestrict (range B)
  let x := Z.subtype.dualMap.domRestrict (range X)
  have low : range (B.domRestrict L) ≤ Submodule.map (range B).subtype (ker b) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨⟨B v,⟨v,rfl⟩⟩,?_,rfl⟩
    exact LinearMap.ext fun z => old _ v.property _ z.property
  have high : Submodule.map (range X).subtype (ker x) ≤ (L ⊔ Z).dualAnnihilator := by
    rintro _ ⟨⟨_,⟨v,rfl⟩⟩,hz,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).2
    intro t ht
    obtain ⟨u,hu,z,hz',rfl⟩ := Submodule.mem_sup.mp ht
    change X v (u + z) = 0
    rw [map_add,right _ hu,zero_add]
    exact LinearMap.congr_fun (show x ⟨X v,⟨v,rfl⟩⟩ = 0 from hz) ⟨z,hz'⟩
  have sub : range x ≤ range b := by
    rintro _ ⟨⟨_,⟨v,rfl⟩⟩,rfl⟩
    exact ⟨⟨B v,⟨v,rfl⟩⟩, LinearMap.ext fun z => same v _ z.property⟩
  have h := Submodule.finrank_mono low
  have g := Submodule.finrank_mono high
  rw [← ((range B).equivSubtypeMap (ker b)).finrank_eq] at h
  rw [← ((range X).equivSubtypeMap (ker x)).finrank_eq] at g
  have b' := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(range B)) (V₂ := Dual K Z) b
  have x' := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(range X)) (V₂ := Dual K Z) x
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (L ⊔ Z)
  have i := Submodule.finrank_mono sub
  omega


/-- In the one remaining dimension, two radicals carrying the distinct
coordinate eigenvalues cannot both survive. -/
theorem one_side (D Z₀ Z₁ : Submodule K V) (h₀ : Z₀ ≤ D) (h₁ : Z₁ ≤ D)
    (T : V →ₗ[K] V) (zero : ∀ z ∈ Z₀, T z = 0) (one : ∀ z ∈ Z₁, T z = z)
    (dim : finrank K D ≤ 1) : Z₀ = ⊥ ∨ Z₁ = ⊥ := by
  have h : finrank K ↥(Z₀ ⊔ Z₁) ≤ 1 := (Submodule.finrank_mono (sup_le h₀ h₁)).trans dim
  have j : finrank K ↥(Z₀ ⊓ Z₁) = 0 := by
    rw [Submodule.finrank_eq_zero,Submodule.eq_bot_iff]
    intro z hz
    exact (one z hz.2).symm.trans (zero z hz.1)
  have a := Submodule.finrank_sup_add_finrank_inf_eq Z₀ Z₁
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero]
  omega

end Rank

section Operators
variable {V I : Type} [AddCommGroup V] [Module K V]

/-- If the two projections of a lower-degree space span the quotient
and commute with the coordinate operators, commutation and idempotence
on the lower-degree space extend to all classes. -/
theorem projected_identities (T : I → V →ₗ[K] V) (P : Bool → V →ₗ[K] V)
    (L : Submodule K V)
    (span : ∀ u : V, ∃ x ∈ L, ∃ y ∈ L, P false x + P true y = u)
    (blocks : ∀ b i x, T i (P b x) = P b (T i x))
    (idem : ∀ i x, x ∈ L → T i (T i x) = T i x)
    (comm : ∀ i j x, x ∈ L → T i (T j x) = T j (T i x)) :
    (∀ i x, T i (T i x) = T i x) ∧ (∀ i j x, T i (T j x) = T j (T i x)) := by
  constructor
  · intro i u
    obtain ⟨x,hx,y,hy,rfl⟩ := span u
    simp only [map_add,blocks,idem i x hx,idem i y hy]
  · intro i j u
    obtain ⟨x,hx,y,hy,rfl⟩ := span u
    simp only [map_add,blocks,comm i j x hx,comm i j y hy]

end Operators
end
end Moments16
