import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Two observations about the arity threshold for reading a uniform model.
A unique lift through a majority-closed relation preserves majority.
Observations on pairs preserve this closure when fixed.  The five Horn
implications at a tree node instead use the parity of a triple.
-/

namespace ObservationArity

open Finset

def med (a b c : Bool) : Bool := if a == b then a else c

def majority {I : Type*} (x y z : I → Bool) (i : I) := med (x i) (y i) (z i)

def Closed {I : Type*} (R : (I → Bool) → Prop) : Prop :=
  ∀ x y z, R x → R y → R z → R (majority x y z)

theorem pair_choice : ∀ a b c d e f : Bool,
    (med a b c, med d e f) = (a,d) ∨
    (med a b c, med d e f) = (b,e) ∨
    (med a b c, med d e f) = (c,f) := by decide

theorem fix_pair {J : Type*} {R : (J → Bool) → Prop} (closed : Closed R)
    (i j : J) (test : Bool × Bool → Prop) :
    Closed (fun w => R w ∧ test (w i, w j)) := by
  rintro x y z ⟨hx,tx⟩ ⟨hy,ty⟩ ⟨hz,tz⟩
  refine ⟨closed x y z hx hy hz, ?_⟩
  unfold majority
  rcases pair_choice (x i) (y i) (z i) (x j) (y j) (z j) with h | h | h
  · exact h.symm ▸ tx
  · exact h.symm ▸ ty
  · exact h.symm ▸ tz

def Preserves {I : Type*} (f : (I → Bool) → Bool) : Prop :=
  ∀ x y z, f (majority x y z) = med (f x) (f y) (f z)

/-- Fixing the extra observations leaves a unique model at each visible input. -/
theorem unique_lift {I J : Type*} {R : (J → Bool) → Prop} (closed : Closed R)
    (read : I → J) (pin : J) (lift : (I → Bool) → (J → Bool))
    (ok : ∀ x, R (lift x)) (visible : ∀ x i, lift x (read i) = x i)
    (unique : ∀ x y, R y → (∀ i, y (read i) = x i) → lift x = y) :
    Preserves (fun x => lift x pin) := by
  intro x y z
  have h : lift (majority x y z) = majority (lift x) (lift y) (lift z) := by
    apply unique _ _ (closed _ _ _ (ok x) (ok y) (ok z))
    intro i
    simp [majority, visible]
  exact congrFun h pin

variable {I : Type*} [Fintype I]

def Certifies (g : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → g y = g x

theorem cert_small (g : (I → Bool) → Bool)
    (closed : ∀ b, Closed (fun w => g w = b)) (x : I → Bool) :
    ∃ S : Finset I, S.card ≤ 2 ∧ Certifies g x S := by
  classical
  let options := (univ : Finset (Finset I)).filter (Certifies g x)
  have mem (T : Finset I) : T ∈ options ↔ Certifies g x T := by
    simp [options]
  have full : Certifies g x univ := by
    intro y h
    exact congrArg g (funext fun i => h i (mem_univ _))
  obtain ⟨S,hs,least⟩ := exists_min_image options Finset.card ⟨univ, (mem _).mpr full⟩
  have cert := (mem _).mp hs
  refine ⟨S, ?_, cert⟩
  by_contra! large
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp large
  have miss (u : I) (hu : u ∈ S) :
      ∃ y, (∀ l ∈ S.erase u, y l = x l) ∧ g y = !(g x) := by
    have fail : ¬Certifies g x (S.erase u) :=
      fun z => (card_erase_lt_of_mem hu).not_ge (least _ ((mem _).mpr z))
    unfold Certifies at fail
    push_neg at fail
    obtain ⟨y,agree,diff⟩ := fail
    exact ⟨y,agree, by cases e : g x <;> simp [e] at diff ⊢ <;> exact diff⟩
  obtain ⟨p,hp,ep⟩ := miss i hi
  obtain ⟨q,hq,eq⟩ := miss j hj
  obtain ⟨r,hr,er⟩ := miss k hk
  have h := closed _ p q r ep eq er
  have good : g (majority p q r) = g x := by
    apply cert
    intro l hl
    by_cases a : l = i
    · subst l
      rw [majority,hq i (mem_erase.mpr ⟨ij,hi⟩),hr i (mem_erase.mpr ⟨ik,hi⟩)]
      cases p i <;> cases x i <;> decide
    by_cases b : l = j
    · subst l
      rw [majority,hp j (mem_erase.mpr ⟨a,hj⟩),hr j (mem_erase.mpr ⟨jk,hj⟩)]
      cases q j <;> cases x j <;> decide
    simp [majority,med,hp l (mem_erase.mpr ⟨a,hl⟩),hq l (mem_erase.mpr ⟨b,hl⟩)]
  have bad := good.symm.trans h
  cases e : g x <;> simp [e] at bad

theorem cert_iff (g : (I → Bool) → Bool) :
    (∀ x, ∃ S : Finset I, S.card ≤ 2 ∧ Certifies g x S) ↔
    ∀ b, Closed (fun w => g w = b) := by
  classical
  refine ⟨?_, fun h => cert_small g h⟩
  intro small b x y z hx hy hz
  obtain ⟨S,hs,cert⟩ := small (majority x y z)
  by_contra bad
  have miss (w : I → Bool) (hw : g w = b) :
      ∃ i ∈ S, w i ≠ majority x y z i := by
    by_contra! h
    exact bad ((cert w h).symm.trans hw)
  obtain ⟨i,hi,xi⟩ := miss x hx
  obtain ⟨j,hj,yj⟩ := miss y hy
  obtain ⟨k,hk,zk⟩ := miss z hz
  apply hs.not_gt
  apply two_lt_card.mpr
  refine ⟨i,hi,j,hj,k,hk,?_,?_,?_⟩
  · rintro rfl
    exact (show ∀ a b c, a ≠ med a b c → b ≠ med a b c → False by decide)
      (x i) (y i) (z i) xi yj
  · rintro rfl
    exact (show ∀ a b c, a ≠ med a b c → c ≠ med a b c → False by decide)
      (x i) (y i) (z i) xi zk
  · rintro rfl
    exact (show ∀ a b c, b ≠ med a b c → c ≠ med a b c → False by decide)
      (x j) (y j) (z j) yj zk

theorem constant_of_edges {R : Type*} (f : (I → Bool) → R)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ∀ x y, f x = f y := by
  classical
  have aux (s : Finset I) (x y : I → Bool) (hs : ∀ j, j ∉ s → x j = y j) :
      f x = f y := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have e : x = y := funext fun j => hs j (notMem_empty _)
      rw [e]
    | @insert i s _ ih =>
      let z := Function.update x i (y i)
      refine (h i x z (fun j hj => by simp [z,hj])).trans (ih z ?_)
      intro j hj
      by_cases e : j = i
      · simp [z,e]
      · simpa [z,e] using hs j (by simp [hj,e])
  exact fun x y => aux univ x y (by simp)

theorem literal_or_constant (f : (I → Bool) → Bool) (pres : Preserves f) :
    (∀ x y, f x = f y) ∨ ∃ i, ∀ x y, x i = y i → f x = f y := by
  classical
  by_cases h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x = f y
  · exact Or.inl (constant_of_edges f h)
  push_neg at h
  obtain ⟨i,a,b,edge,diff⟩ := h
  have same (z) : f z = f (majority a b z) := by
    rw [pres]
    simp [med,diff]
  refine Or.inr ⟨i, ?_⟩
  intro x y agree
  rw [same x, same y]
  congr 1
  funext j
  by_cases e : j = i
  · simp [majority,e,agree]
  · simp [majority,med,edge j e]


variable {S : Type*} [Fintype S]

/-- The number of fixed extra observations for which the pin is true. -/
def weight (f : S → (I → Bool) → Bool) (x : I → Bool) : ℤ :=
  ∑ s, if f s x then 1 else 0

/-- Every slope is independent of the other coordinates. -/
theorem parallel [DecidableEq I] (f : S → (I → Bool) → Bool)
    (pres : ∀ s, Preserves (f s)) (i : I) (x y : I → Bool) :
    weight f (Function.update x i false) - weight f (Function.update x i true) =
    weight f (Function.update y i false) - weight f (Function.update y i true) := by
  unfold weight
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rcases literal_or_constant _ (pres s) with h | ⟨j,dep⟩
  · rw [h (Function.update x i false) (Function.update x i true),
        h (Function.update y i false) (Function.update y i true)]
    simp
  · by_cases e : j = i
    · subst j
      rw [dep (Function.update x i false) (Function.update y i false) (by simp),
          dep (Function.update x i true) (Function.update y i true) (by simp)]
    · rw [dep (Function.update x i false) (Function.update x i true) (by simp [e]),
          dep (Function.update y i false) (Function.update y i true) (by simp [e])]
      simp

/-- If every single-bit marginal stays fair, every visible word has
the same count after the pin.  The displayed sum counts each edge twice. -/
theorem uniform [DecidableEq I] (f : S → (I → Bool) → Bool)
    (pres : ∀ s, Preserves (f s))
    (fair : ∀ i, ∑ x : I → Bool,
        (weight f (Function.update x i false) - weight f (Function.update x i true)) = 0) :
    ∀ x y, weight f x = weight f y := by
  classical
  have flat (i : I) (x : I → Bool) :
      weight f (Function.update x i false) = weight f (Function.update x i true) := by
    have h := fair i
    have hz := sum_congr (s₁ := (univ : Finset (I → Bool))) rfl
      (fun y _ => parallel f pres i y x)
    rw [hz, sum_const, card_univ, nsmul_eq_mul] at h
    have p : (Fintype.card (I → Bool) : ℤ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left p)
  apply constant_of_edges
  intro i x y e
  have clamp (z : I → Bool) : weight f z = weight f (Function.update z i false) := by
    have e' : Function.update z i (z i) = z := Function.update_eq_self _ _
    cases hz : z i
    · rw [hz] at e'
      rw [e']
    · rw [hz] at e'
      rw [flat i z, e']
  have same : Function.update x i false = Function.update y i false := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h,e j h]
  exact (clamp x).trans ((congrArg (weight f) same).trans (clamp y).symm)

def legal (a b : Bool) (w : Bool × Bool × Bool) : Prop :=
  (w.1 = true → a = true) ∧ (w.1 = true → b = true) ∧
  (w.2.1 = true → a = false) ∧ (w.2.2 = true → a = true) ∧
  (w.2.2 = true → b = false)

def node (a b r : Bool) := (a && b && r, !a && r, a && !b && r)
def read (w : Bool × Bool × Bool) := xor (xor w.1 w.2.1) w.2.2

theorem node_ok : ∀ a b r : Bool, legal a b (node a b r) ∧ read (node a b r) = r := by
  unfold legal
  decide

theorem node_unique : ∀ (a b : Bool) (w : Bool × Bool × Bool),
    legal a b w → node a b (read w) = w := by
  unfold legal
  decide

/-- Each position in the three witness words differs from their
majority in at most one word, so it can be controlled by one literal. -/
def switchBit (a b c : Bool) (w : Bool × Bool × Bool) :=
  let m := med a b c
  if a != m then xor m w.1 else
  if b != m then xor m w.2.1 else
  if c != m then xor m w.2.2 else m

def recode {J : Type*} (p q r : J → Bool) (w : Bool × Bool × Bool) (i : J) :=
  switchBit (p i) (q i) (r i) w

theorem bit_cases : ∀ a b c : Bool,
    switchBit a b c (false,false,false) = med a b c ∧
    switchBit a b c (true,false,false) = a ∧
    switchBit a b c (false,true,false) = b ∧
    switchBit a b c (false,false,true) = c := by decide

/-- One operation with a non-closed fibre can read every new fair bit. -/
theorem read_any {J : Type*} (g : (J → Bool) → Bool) (p q r : J → Bool)
    (hq : g q = g p) (hr : g r = g p) (diff : g p ≠ g (majority p q r))
    (a b s : Bool) :
    g (recode p q r (node a b s)) = g p ↔ s = true := by
  have z : recode p q r (false,false,false) = majority p q r :=
    funext fun i => (bit_cases (p i) (q i) (r i)).1
  have x : recode p q r (true,false,false) = p :=
    funext fun i => (bit_cases (p i) (q i) (r i)).2.1
  have y : recode p q r (false,true,false) = q :=
    funext fun i => (bit_cases (p i) (q i) (r i)).2.2.1
  have w : recode p q r (false,false,true) = r :=
    funext fun i => (bit_cases (p i) (q i) (r i)).2.2.2
  cases a <;> cases b <;> cases s <;> simp [node, z, x, y, w, hq, hr, Ne.symm diff]

/-- On a square every function depending on both coordinates
is disjunction or parity after possibly complementing inputs and output. -/
def table (a b c d x y : Bool) := if x then (if y then d else c) else (if y then b else a)

theorem square_cases : ∀ a b c d : Bool,
    (a ≠ c ∨ b ≠ d) → (a ≠ b ∨ c ≠ d) →
    ∃ u v w : Bool, (∀ x y : Bool,
      xor (table a b c d (xor x u) (xor y v)) w = (x || y)) ∨
    (∀ x y : Bool, xor (table a b c d (xor x u) (xor y v)) w = xor x y) := by
  decide


end ObservationArity
