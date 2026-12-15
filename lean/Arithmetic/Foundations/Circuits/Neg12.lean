import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Bool.Basic

/-! Positive tests and the parity of nested cuts. -/
namespace PositiveTests

variable {X Y : Type*} [Preorder X] [Preorder Y]

abbrev Tests (X : Type*) := (X → Prop) → Prop

def Fits (U : Tests X) (h : ℕ) (f : X → Bool) : Prop :=
  ∃ r : X → ℕ, Monotone r ∧ (∀ x, r x ≤ 2*h + 1) ∧
    (∀ x, r x % 2 = (f x).toNat) ∧ (∀ j, U fun x => j ≤ r x)

def Sections (U : Tests X) (V : Tests Y) (W : Tests (X × Y)) : Prop :=
  ∀ P, W P → (∀ y, U fun x => P (x,y)) ∧ (∀ x, V fun y => P (x,y))

variable {U : Tests X} {V : Tests Y} {W : Tests (X × Y)}
    {f : X → Bool} {g : Y → Bool} {h : ℕ}

/-- Freeze one argument at a rejection, then freeze the other at a rejection
of largest rank on this section. The two resulting cut budgets add to h. -/
theorem or_split [Fintype X] [OrderBot X] [OrderBot Y]
    (h0 : f ⊥ = false) (k0 : g ⊥ = false) (sec : Sections U V W)
    (empty : U fun _ => False)
    (m : Fits W h fun z => f z.1 || g z.2) :
    ∃ a b, a + b = h ∧ Fits U a f ∧ Fits V b g := by
  classical
  obtain ⟨r, hr, hb, hp, hu⟩ := m
  let D := Finset.univ.filter (fun x => f x = false)
  have dn : D.Nonempty := ⟨⊥, by simp [D,h0]⟩
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image D (fun x => r (x,⊥)) dn
  have fz : f z = false := (Finset.mem_filter.mp hz).2
  let a := r (z,⊥) / 2
  have ra : r (z,⊥) = 2*a := by
    have e : r (z,⊥) % 2 = 0 := by simpa [fz,k0] using hp (z,⊥)
    unfold a
    omega
  have ha : a ≤ h := by have := hb (z,⊥); omega
  refine ⟨a,h-a,by omega,?_,?_⟩
  · refine ⟨fun x => min (r (x,⊥)) (2*a+1),?_,fun _ => min_le_right _ _,?_,?_⟩
    · intro x x' hxx
      exact min_le_min (hr (show (x,(⊥ : Y)) ≤ (x',⊥) from ⟨hxx,le_rfl⟩)) le_rfl
    · intro x
      have e : r (x,⊥) % 2 = (f x).toNat := by simpa [k0] using hp (x,⊥)
      cases hx : f x with
      | false =>
        have le := hm x (by simp [D,hx])
        rw [hx] at e
        change r (x,⊥) ≤ r (z,⊥) at le
        change min (r (x,⊥)) (2*a+1) % 2 = 0
        rw [min_eq_left (show r (x,⊥) ≤ 2*a+1 from by omega)]
        exact e
      | true =>
        rw [hx] at e
        change min (r (x,⊥)) (2*a+1) % 2 = 1
        change r (x,⊥) % 2 = 1 at e
        omega
    · intro j
      by_cases hj : j ≤ 2*a+1
      · simpa only [le_min_iff, hj, and_true] using (sec _ (hu j)).1 ⊥
      · simpa only [le_min_iff, hj, and_false] using empty
  · have he (y : Y) : 2*a ≤ r (z,y) := by
      rw [← ra]
      exact hr (show (z,(⊥ : Y)) ≤ (z,y) from ⟨le_rfl,bot_le⟩)
    refine ⟨fun y => r (z,y) - 2*a,?_,?_,?_,?_⟩
    · intro y y' hyy
      exact Nat.sub_le_sub_right (hr (show (z,y) ≤ (z,y') from ⟨le_rfl,hyy⟩)) _
    · intro y
      have := hb (z,y)
      change r (z,y) - 2*a ≤ 2*(h-a) + 1
      omega
    · intro y
      have e : r (z,y) % 2 = (g y).toNat := by simpa [fz] using hp (z,y)
      have := he y
      change (r (z,y) - 2*a) % 2 = _
      omega
    · intro j
      have same : (fun y => j ≤ r (z,y) - 2*a) = (fun y => j + 2*a ≤ r (z,y)) := by
        funext y
        have := he y
        exact propext (by omega)
      rw [same]
      exact (sec _ (hu _)).2 z


def Rectangles (U : Tests X) (V : Tests Y) (W : Tests (X × Y)) : Prop :=
  ∀ (D : X × Y → Prop) (A : X × Y → X → Prop) (B : X × Y → Y → Prop),
    (∀ z, U (A z)) → (∀ z, V (B z)) →
    W (fun p => ∃ z, D z ∧ A z p.1 ∧ B z p.2)

def joinRank (i j : ℕ) : ℕ :=
  2*(i/2 + j/2) + max (i%2) (j%2)

theorem joinRank_mono {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    joinRank i j ≤ joinRank i' j' := by
  unfold joinRank
  omega

/-- The odd and even cuts come from unions of rectangles. -/
theorem or_join {a b : ℕ} (rect : Rectangles U V W)
    (m : Fits U a f) (n : Fits V b g) :
    Fits W (a+b) (fun z => f z.1 || g z.2) := by
  obtain ⟨r, hr, hb, hp, hu⟩ := m
  obtain ⟨s, hs, sb, sp, sv⟩ := n
  let t := fun p : X × Y => joinRank (r p.1) (s p.2)
  refine ⟨t,?_,?_,?_,?_⟩
  · intro p q h
    exact joinRank_mono (hr h.1) (hs h.2)
  · intro p
    have := hb p.1
    have := sb p.2
    unfold t joinRank
    omega
  · intro p
    unfold t joinRank
    rw [hp,sp]
    cases e : f p.1 <;> cases e2 : g p.2 <;> simp [e,e2]
  · intro j
    let D := fun z => j ≤ t z
    let A := fun (z : X × Y) (x : X) => r z.1 ≤ r x
    let B := fun (z : X × Y) (y : Y) => s z.2 ≤ s y
    have same : D = (fun p => ∃ z, D z ∧ A z p.1 ∧ B z p.2) := by
      funext p
      apply propext
      constructor
      · intro hp
        exact ⟨p,hp,le_rfl,le_rfl⟩
      · rintro ⟨z,hz,hx,hy⟩
        exact (show j ≤ t z from hz).trans (joinRank_mono hx hy)
    change W D
    rw [same]
    exact rect D A B (fun z => hu (r z.1)) (fun z => sv (s z.2))

/-- Reversing the order swaps conjunction and disjunction. -/
def dualTests (U : Tests X) : Tests Xᵒᵈ := fun P =>
  U (fun x => ¬ P (OrderDual.toDual x))

theorem dual {r : X → ℕ} (hr : Monotone r)
    (hb : ∀ x, r x ≤ 2*h+1) (hp : ∀ x, r x % 2 = (f x).toNat)
    (hu : ∀ j, U fun x => j ≤ r x) :
    Fits (dualTests U) h (fun x => !(f (OrderDual.ofDual x))) := by
  refine ⟨fun x => 2*h+1 - r (OrderDual.ofDual x), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Nat.sub_le_sub_left (hr (show OrderDual.ofDual y ≤ OrderDual.ofDual x from hxy)) _
  · intro x
    exact Nat.sub_le _ _
  · intro x
    have b := hb (OrderDual.ofDual x)
    have p := hp (OrderDual.ofDual x)
    change (2*h+1 - r (OrderDual.ofDual x)) % 2 = (!f (OrderDual.ofDual x)).toNat
    cases e : f (OrderDual.ofDual x) <;> rw [e] at p <;> simp only [Bool.not_true, Bool.not_false,
      Bool.toNat_false, Bool.toNat_true] at p ⊢ <;> omega
  · intro j
    change U (fun x => ¬ j ≤ 2*h+1 - r x)
    have same : (fun x => ¬ j ≤ 2*h+1 - r x) = (fun x => (2*h+2-j) ≤ r x) := by
      funext x
      have b := hb x
      exact propext (by omega)
    rw [same]
    exact hu _

theorem Fits.dualized (hc : Fits U h f) : Fits (dualTests U) h (fun x => !(f (OrderDual.ofDual x))) := by
  obtain ⟨r, hr, hb, hp, hu⟩ := hc
  exact dual hr hb hp hu

theorem Fits.back (hc : Fits (dualTests U) h (fun x => !(f (OrderDual.ofDual x)))) :
    Fits U h f := by
  have hd := hc.dualized
  change Fits (fun P => U (fun x => ¬ ¬ P x)) h (fun x : X => !(!f x)) at hd
  simpa using hd

theorem and_split [Fintype X] [OrderTop X] [OrderTop Y]
    (h1 : f ⊤ = true) (k1 : g ⊤ = true) (sec : Sections U V W)
    (full : U fun _ => True)
    (m : Fits W h fun z => f z.1 && g z.2) :
    ∃ a b, a + b = h ∧ Fits U a f ∧ Fits V b g := by
  let U' := dualTests U
  let V' := dualTests V
  let W' : Tests (Xᵒᵈ × Yᵒᵈ) := fun P => W fun z => ¬ P (OrderDual.toDual z.1,OrderDual.toDual z.2)
  let F := fun x => !(f (OrderDual.ofDual x))
  let G := fun y => !(g (OrderDual.ofDual y))
  have sec' : Sections U' V' W' := by
    intro P hw
    exact ⟨(sec _ hw).1, (sec _ hw).2⟩
  have E : U' fun _ => False := by simpa [U',dualTests] using full
  have H : F ⊥ = false := by simp [F,h1]
  have K : G ⊥ = false := by simp [G,k1]
  have A := m.dualized
  have B : Fits W' h (fun z => F z.1 || G z.2) := by
    unfold F G
    simp only [Bool.not_and] at A
    exact A
  obtain ⟨a,b,e,ha,hb⟩ := or_split H K sec' E B
  exact ⟨a,b,e,ha.back,hb.back⟩

/-! The splice identity used to merge two consecutive intervals of cuts. -/

def interval (r : X → ℕ) (f : X → Bool) (i j : ℕ) (x : X) : Prop :=
  2*j+1 ≤ r x ∨ (2*i+1 ≤ r x ∧ f x = true)

theorem interval_up {r : X → ℕ} (hr : Monotone r) (hf : Monotone f)
    (i j : ℕ) {x y : X} (hxy : x ≤ y) (a : interval r f i j x) : interval r f i j y := by
  rcases a with e | ⟨e,t⟩
  · exact Or.inl (e.trans (hr hxy))
  · have := hf hxy
    rw [t] at this
    exact Or.inr ⟨e.trans (hr hxy), le_antisymm (by cases f y <;> decide) this⟩

omit [Preorder X] in
theorem interval_splice {r : X → ℕ} (hp : ∀ x, r x % 2 = (f x).toNat)
    {i j k : ℕ} (ik : i < k) (_kj : k ≤ j) (x : X) :
    interval r f i j x ↔ interval r f k j x ∨
      (interval r f i (k-1) x ∧ ¬2*k ≤ r x) := by
  have p := hp x
  unfold interval
  cases e : f x <;> rw [e] at p <;> simp at p ⊢ <;> omega

omit [Preorder X] in
theorem interval_full {r : X → ℕ} (hp : ∀ x, r x % 2 = (f x).toNat)
    (hb : ∀ x, r x ≤ 2*h + 1) (x : X) :
    interval r f 0 h x ↔ f x = true := by
  have p := hp x
  have b := hb x
  unfold interval
  cases e : f x <;> rw [e] at p <;> simp at p ⊢ <;> omega

omit [Preorder X] in
theorem interval_single {r : X → ℕ} (i : ℕ) (x : X) :
    interval r f i i x ↔ 2*i+1 ≤ r x := by
  unfold interval
  tauto

section Boundary
variable {L : Type*} [Lattice L]
    {A B C T : L → Prop}
    (ac : ∀ x, C x → A x)
    (branch : ∀ x, T x ↔ C x ∨ (A x ∧ ¬B x))
    (inc : ∀ x y, x ≤ y → T x → T y)
    (test : ∀ x y, x ≤ y → B x → B y)

include branch inc test in
theorem lower_boundary (P : L → Prop) (p : ∀ y, P y → ¬ B y)
    (cover : ∀ x, ¬B x → ∃ y, P y ∧ x ≤ y) (x : L) :
    T x ↔ C x ∨ ∃ y, P y ∧ A (x ⊓ y) := by
  constructor
  · intro h
    rcases (branch x).mp h with c | ⟨a,b⟩
    · exact Or.inl c
    · obtain ⟨y,hy,hxy⟩ := cover x b
      exact Or.inr ⟨y,hy,by rwa [inf_eq_left.mpr hxy]⟩
  · rintro (c|⟨y,hy,a⟩)
    · exact (branch x).mpr (.inl c)
    · exact inc _ x inf_le_left ((branch _).mpr
        (.inr ⟨a, fun b => p y hy (test _ y inf_le_right b)⟩))

include ac branch inc test in
theorem upper_boundary (P : L → Prop) (p : ∀ y, P y → B y)
    (cover : ∀ x, B x → ∃ y, P y ∧ y ≤ x) (x : L) :
    T x ↔ A x ∧ ∀ y, P y → C (x ⊔ y) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · exact ((branch x).mp h).elim (ac x) And.left
    · intro y hy
      exact ((branch _).mp (inc x (x ⊔ y) le_sup_left h)).resolve_right
        (fun z => z.2 (test y _ le_sup_right (p y hy)))
  · rintro ⟨a,hs⟩
    by_cases b : B x
    · obtain ⟨y,hy,hyx⟩ := cover x b
      exact (branch _).mpr (.inl (by simpa [sup_eq_left.mpr hyx] using hs y hy))
    · exact (branch _).mpr (.inr ⟨a,b⟩)
end Boundary

end PositiveTests
