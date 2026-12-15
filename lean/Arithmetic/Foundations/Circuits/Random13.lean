import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Common reconstructions and the cost of falling answers.

The grid theorem is stated without finiteness of either the observations
or the questions. We scale every probability by the common denominator d.
A realization carries an integer rank w, with w and every w + answer
increasing. Its rank, including the rank at the bottom, is at most h.
-/

namespace RandomReconstruction
open Finset
variable {X J : Type*} [Preorder X]

/-- Totals of the lower and upper endpoints along a list of ordered pairs
whose last point is at most x. No truncated subtraction is used. -/
inductive Charges (L U : X → J → ℕ) : X → ℕ → ℕ → Prop where
  | empty (x : X) : Charges L U x 0 0
  | move {x y : X} {a b : ℕ} : Charges L U x a b → x ≤ y → Charges L U y a b
  | pair {x y : X} {a b : ℕ} (j : J) :
      Charges L U x a b → x ≤ y → Charges L U y (a + L x j) (b + U y j)

def Law (L U : X → J → ℕ) (d h : ℕ) : Prop :=
  ∃ (w : ℕ → X → ℕ) (g : ℕ → X → J → ℕ),
    (∀ r < d, (∀ x, w r x ≤ h) ∧ Monotone (w r) ∧
       (∀ x j, g r x j ≤ 1) ∧ ∀ j, Monotone (fun x => w r x + g r x j)) ∧
    (∀ x j, L x j ≤ ∑ r ∈ range d, g r x j) ∧
    (∀ x j, ∑ r ∈ range d, g r x j ≤ U x j)

/-- Summing the shifted floors recovers the numerator exactly. -/
theorem sum_shift {d : ℕ} (hd : 0 < d) (v : ℕ) :
    ∑ r ∈ range d, (v + r) / d = v := by
  induction v with
  | zero =>
    apply sum_eq_zero
    intro r hr
    rw [zero_add, Nat.div_eq_of_lt (mem_range.mp hr)]
  | succ v ih =>
    have e := sum_range_succ' (fun r => (v + r) / d) d
    rw [sum_range_succ, ih, Nat.add_div_right _ hd, Nat.add_zero] at e
    have f : (∑ r ∈ range d, (v.succ + r) / d) =
             ∑ r ∈ range d, (v + (r + 1)) / d := by
      apply sum_congr rfl
      intro r _
      rw [show v.succ + r = v + (r + 1) by omega]
    rw [f]
    simp only [Nat.add_zero] at e
    omega

/-- The deterministic dual potential and the simultaneous increasing lifts. -/
theorem potentials {L U : X → J → ℕ} {b : ℕ}
    (h : ∀ x a c, Charges L U x a c → a ≤ c + b) :
    ∃ (A : X → ℕ) (B : J → X → ℕ), Monotone A ∧ (∀ x, A x ≤ b) ∧
      (∀ j, Monotone (B j)) ∧
      ∀ x j, A x + L x j ≤ B j x ∧ B j x ≤ A x + U x j := by
  classical
  let P (x : X) (n : ℕ) := ∃ c, Charges L U x (n + c) c
  let A (x : X) := Nat.findGreatest (P x) b
  have hab (x : X) : A x ≤ b := Nat.findGreatest_le b
  have hap (x : X) : P x (A x) :=
    Nat.findGreatest_spec (Nat.zero_le b) (show P x 0 from ⟨0, .empty x⟩)
  have maxA (x : X) (n : ℕ) (hp : P x n) : n ≤ A x := by
    apply Nat.le_findGreatest _ hp
    obtain ⟨c,hc⟩ := hp
    have bound := h _ _ _ hc
    omega
  have ma : Monotone A := by
    intro x y hxy
    obtain ⟨c,hc⟩ := hap x
    exact maxA y (A x) ⟨c, hc.move hxy⟩
  have step (x y : X) (j : J) (hxy : x ≤ y) : A x + L x j ≤ A y + U y j := by
    by_cases hx : A x + L x j ≤ U y j
    · omega
    obtain ⟨c,hc⟩ := hap x
    have hpair := hc.pair j hxy
    have hm : P y (A x + L x j - U y j) := by
      refine ⟨c + U y j, ?_⟩
      rw [show A x + L x j - U y j + (c + U y j) = A x + c + L x j by omega]
      exact hpair
    exact Nat.sub_le_iff_le_add.mp (maxA _ _ hm)
  let Q (j : J) (x : X) (n : ℕ) := ∃ y, y ≤ x ∧ n = A y + L y j
  let B (j : J) (x : X) := Nat.findGreatest (Q j x) (A x + U x j)
  have bot (x : X) (j : J) : Q j x (A x + L x j) := ⟨x, le_rfl, rfl⟩
  have mb (j : J) : Monotone (B j) := by
    intro x y hxy
    have hq : Q j x (B j x) :=
      Nat.findGreatest_spec (step x x j le_rfl) (bot x j)
    obtain ⟨z,hz,hb⟩ := hq
    rw [hb]
    exact Nat.le_findGreatest (step z y j (le_trans hz hxy))
      (show Q j y _ from ⟨z, le_trans hz hxy, rfl⟩)
  exact ⟨A, B, ma, hab, mb, fun x j =>
    ⟨Nat.le_findGreatest (step x x j le_rfl) (bot x j), Nat.findGreatest_le _⟩⟩

/-- Exact characterization for all intervals with common denominator d.
On the left there are exactly d equally weighted slots, repetitions allowed.
On the right each list can choose a different question at every step. -/
theorem law_iff {L U : X → J → ℕ} {d h : ℕ} (hd : 0 < d) (hu : ∀ x j, U x j ≤ d) :
    Law L U d h ↔ ∀ x a b, Charges L U x a b → a ≤ b + h * d := by
  constructor
  · rintro ⟨w,g,hg,hl,hr⟩ x a b hc
    let A (z : X) := ∑ r ∈ range d, w r z
    have ma : Monotone A := by
      intro y z hyz
      exact sum_le_sum fun r h => (hg r (mem_range.mp h)).2.1 hyz
    have step (y z : X) (j : J) (hyz : y ≤ z) : A y + L y j ≤ A z + U z j := by
      have hm : (∑ r ∈ range d, (w r y + g r y j)) ≤
                ∑ r ∈ range d, (w r z + g r z j) :=
        sum_le_sum fun r h => (hg r (mem_range.mp h)).2.2.2 j hyz
      rw [sum_add_distrib, sum_add_distrib] at hm
      exact le_trans (Nat.add_le_add_left (hl y j) _) (le_trans hm
        (Nat.add_le_add_left (hr z j) _))
    have bound : A x ≤ h * d := by
      have pass : A x ≤ ∑ _ ∈ range d, h :=
        sum_le_sum fun r hr => (hg r (mem_range.mp hr)).1 x
      simpa [sum_const, card_range, Nat.nsmul_eq_mul, Nat.mul_comm] using pass
    suffices htop : a ≤ b + A x by omega
    clear bound
    induction hc with
    | empty => omega
    | move _ hxy ih => exact le_trans ih (Nat.add_le_add_left (ma hxy) _)
    | @pair x y a b j _ hxy ih =>
      have hs := step x y j hxy
      omega
  · intro hc
    obtain ⟨A,B,ma,ha,mb,hb⟩ := potentials hc
    let w (r : ℕ) (x : X) := (A x + r) / d
    let g (r : ℕ) (x : X) (j : J) := (B j x + r) / d - w r x
    have lo (r : ℕ) (x : X) (j : J) : w r x ≤ (B j x + r) / d := by
      apply Nat.div_le_div_right
      have hi := (hb x j).1
      omega
    have eq (r : ℕ) (x : X) (j : J) : w r x + g r x j = (B j x + r) / d :=
      Nat.add_sub_of_le (lo r x j)
    have total (x : X) (j : J) : A x + (∑ r ∈ range d, g r x j) = B j x := by
      calc
        _ = ∑ r ∈ range d, (w r x + g r x j) := by
          rw [sum_add_distrib, show (∑ r ∈ range d, w r x) = A x from sum_shift hd _]
        _ = B j x := by simp_rw [eq]; exact sum_shift hd _
    refine ⟨w,g,?_,?_,?_⟩
    · intro r hr
      refine ⟨?_,?_,?_,?_⟩
      · intro x
        apply Nat.le_of_lt_succ
        exact (Nat.div_lt_iff_lt_mul hd).2 (show A x + r < (h + 1) * d by
          rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_of_le_of_lt (ha x) hr)
      · intro x y hxy
        exact Nat.div_le_div_right (Nat.add_le_add_right (ma hxy) r)
      · intro x j
        have hi : B j x + r ≤ A x + r + d := by
          have h1 := (hb x j).2
          have h2 := hu x j
          omega
        have hv : (B j x + r) / d ≤ (A x + r + d) / d := Nat.div_le_div_right hi
        rw [Nat.add_div_right _ hd] at hv
        unfold g w
        omega
      · intro j x y hxy
        dsimp
        rw [eq, eq]
        exact Nat.div_le_div_right (Nat.add_le_add_right (mb j hxy) r)
    · intro x j
      have hx := (hb x j).1
      have ht := total x j
      omega
    · intro x j
      have hx := (hb x j).2
      have ht := total x j
      omega


section Joint
/-- The graph of conflicting joint answers. Compatible points extend to
an increasing response, with no constraint on unused points. -/
theorem fits_iff (F : X → Set J) (S : Set X) :
    (∃ G : X → Set J, Monotone G ∧ ∀ x ∈ S, G x = F x) ↔
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y → F x ⊆ F y := by
  constructor
  · rintro ⟨G,hm,hg⟩ x hx y hy hxy
    rw [← hg x hx, ← hg y hy]
    exact hm hxy
  · intro h
    refine ⟨(fun x => {j | ∃ y ∈ S, y ≤ x ∧ j ∈ F y}), ?_, ?_⟩
    · rintro x y hxy j ⟨z,hz,hzx,hj⟩
      exact ⟨z,hz,le_trans hzx hxy,hj⟩
    · intro x hx
      apply Set.ext
      intro j
      constructor
      · rintro ⟨z,hz,hzx,hj⟩
        exact h z hz x hx hzx hj
      · intro hj
        exact ⟨x,hx,le_rfl,hj⟩

/-- An odd path with endpoint indicators u and v. The third argument counts
pairs of internal vertices missed by this particular draw. -/
inductive OddPath : ℕ → ℕ → ℕ → Prop where
  | edge {u v : ℕ} : u + v ≤ 1 → OddPath u v 0
  | extend {u x y v m : ℕ} :
      u + x ≤ 1 → x + y ≤ 1 → OddPath y v m → OddPath u v (1 - (x + y) + m)

theorem missed_pair {u v m : ℕ} (hp : OddPath u v m) : u + v ≤ 1 + m := by
  induction hp with
  | edge => omega
  | extend => omega

/-- One draw in the graph of choices. A counts the anchor, n gives the
three-choice counts at the other vertices, and c counts the violated
edges between vertices. Any choice from each represented vertex works
if c vanishes and the anchor is present. -/
theorem draw_bound {V : Type*} (W : Finset V) (n : V → ℕ) (A c g : ℕ)
    (ha : A ≤ 1)
    (hg : A = 1 → (∀ v ∈ W, 0 < n v) → c = 0 → 1 ≤ g) :
    A + (∑ v ∈ W, n v) ≤ W.card + (∑ v ∈ W, (n v - 1)) + c + g := by
  have right : (∑ v ∈ W, (1 + (n v - 1))) = W.card + ∑ v ∈ W, (n v - 1) := by
    rw [sum_add_distrib]
    simp
  by_cases hn : ∀ v ∈ W, 0 < n v
  · have big : (∑ v ∈ W, n v) ≤ ∑ v ∈ W, (1 + (n v - 1)) :=
      sum_le_sum fun v _ => by omega
    have ok : A ≤ c + g := by
      by_cases ha1 : A = 1
      · by_cases hc : c = 0
        · have := hg ha1 hn hc
          omega
        · omega
      · omega
    omega
  · push_neg at hn
    obtain ⟨v,hv,hzero⟩ := hn
    have small : (∑ v ∈ W, n v) < ∑ v ∈ W, (1 + (n v - 1)) := by
      apply sum_lt_sum (fun _ _ => by omega)
      exact ⟨v,hv,by omega⟩
    omega

/-- A triangle with two or three witnesses owes at most one unit for
each violated internal edge. -/
theorem triangle_charge {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    a + b + c - 1 ≤ a*b + b*c + a*c := by
  have e : ∀ x : ℕ, x ≤ 1 → x = 0 ∨ x = 1 := by omega
  rcases e a ha with rfl|rfl <;> rcases e b hb with rfl|rfl <;>
    rcases e c hc with rfl|rfl <;> decide

/-- Quantitative extraction. Over 3t slots the anchor is owed t selections
and every other triangle is owed 3t in total. The three deficits represent
missed anchor mass, missed triangle mass and the internal path budget.
All variables are counts and the conclusion loses one unit per deficit. -/
theorem extract {V : Type*} (W : Finset V) (t : ℕ) (A c g : ℕ → ℕ) (n : ℕ → V → ℕ)
    (da dv dp : ℕ)
    (ha : ∀ r < 3 * t, A r ≤ 1)
    (hg : ∀ r < 3 * t, A r = 1 → (∀ v ∈ W, 0 < n r v) → c r = 0 → 1 ≤ g r)
    (anchor : t ≤ (∑ r ∈ range (3*t), A r) + da)
    (triangles : 3 * t * W.card ≤
       (∑ r ∈ range (3*t), ∑ v ∈ W, n r v) + dv)
    (paths : (∑ r ∈ range (3*t), ((∑ v ∈ W, (n r v - 1)) + c r)) ≤ dp) :
    t ≤ (∑ r ∈ range (3*t), g r) + da + dv + dp := by
  have each := sum_le_sum (s := range (3*t)) fun r hr =>
    draw_bound W (n r) (A r) (c r) (g r) (ha r (mem_range.mp hr)) (hg r (mem_range.mp hr))
  simp only [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul] at each paths
  omega
end Joint


section NearHalf

/-- A two-step-invariant law on an odd cycle has constant weights. This
also applies to the positive-orientation masses of the reference cycle. -/
theorem odd_uniform {f : ℕ → ℕ} {k : ℕ}
    (period : ∀ n, f (n + (2*k+1)) = f n) (step : ∀ n, f (n+2) = f n) :
    ∀ n, f n = f 0 := by
  have even (n t : ℕ) : f (n+2*t) = f n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n+2*t.succ = n+2*t+2 by omega,step,ih]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      f (n+1) = f ((n+1)+2*k) := (even _ _).symm
      _ = f (n+(2*k+1)) := by rw [show (n+1)+2*k = n+(2*k+1) by omega]
      _ = f 0 := (period n).trans ih

/-- The two marginal equalities imply constancy of the oriented mass.
The shift convention is that a positive orientation advances one place
and a negative one retreats one place. -/
theorem orientation {a b : ℕ → ℕ} {k t : ℕ}
    (period : ∀ n, a (n+(2*k+1)) = a n)
    (here : ∀ n, a n + b n = t) (next : ∀ n, a n + b (n+2) = t) :
    ∀ n, a n = a 0 := by
  apply odd_uniform period
  intro n
  have h := here (n+2)
  have h' := next n
  omega

/-- Saturating both lists of markers determines the mean of a bit.
There are d equally weighted slots. In slot r the lists have capacities
k-1 + bit r and k - bit r. Their demands are given as total counts. -/
theorem recover_mean (d k Y : ℕ) (b p q : ℕ → ℕ)
    (pl : (k-1)*d + Y ≤ ∑ r ∈ range d, p r)
    (ql : k*d ≤ (∑ r ∈ range d, q r) + Y)
    (pc : ∀ r < d, p r ≤ k - 1 + b r)
    (qc : ∀ r < d, q r + b r ≤ k) :
    (∑ r ∈ range d, b r) = Y := by
  have hp := sum_le_sum (s := range d) fun r hr => pc r (mem_range.mp hr)
  have hq := sum_le_sum (s := range d) fun r hr => qc r (mem_range.mp hr)
  rw [sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul,Nat.mul_comm d (k-1)] at hp
  rw [sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul,Nat.mul_comm d k] at hq
  omega

/-- An observation required on the entire available mass holds on each
available slot. No selection can be lost by other restrictions. -/
theorem forced_on_support {d : ℕ} (a b : ℕ → ℕ) (ha : ∀ i < d, a i ≤ b i)
    (hb : (∑ i ∈ range d, b i) ≤ (∑ i ∈ range d, a i)) :
    ∀ i < d, a i = b i := by
  intro i hi
  by_contra hn
  have hlt : (∑ i ∈ range d, a i) < (∑ i ∈ range d, b i) := by
    apply sum_lt_sum (fun j hj => ha j (mem_range.mp hj))
    exact ⟨i,mem_range.mpr hi,lt_of_le_of_ne (ha i hi) hn⟩
  exact (not_lt_of_ge hb) hlt

end NearHalf


section Margins
/-- Rounding a weighted collection of monotone cuts to a single integer
certificate. For a negative answer B ≤ A + b, and for a positive answer
B ≥ A + a. All values may already be multiplied by a denominator. -/
theorem rounded_cut {A B a b j f : ℕ} (hab : b < a) (hf : f ≤ 1)
    (hn : f = 0 → B ≤ A + b) (hp : f = 1 → A + a ≤ B) :
    j < A / (a - b) + f ↔
      (j + 1) * (a - b) ≤ A ∨ (j * (a - b) ≤ A ∧ j * (a - b) + a ≤ B) := by
  have hd : 0 < a - b := by omega
  rw [← Nat.le_div_iff_mul_le hd, ← Nat.le_div_iff_mul_le hd]
  have lo := (Nat.le_div_iff_mul_le hd (x := j) (y := A))
  have hi := (Nat.le_div_iff_mul_le hd (x := j+1) (y := A))
  rw [Nat.add_mul, one_mul] at hi
  by_cases h : f = 0
  · have := hn h
    omega
  · have := hp (by omega)
    omega

/-- A positive cut restricted to the next block dominates the answer.
Overcharging the negative input by at most the changed-word indicator
is sufficient in every row, even for erroneous predictions. -/
theorem block_cut {p n tp tn change : ℕ}
    (hp : p ≤ tp) (hn : tn ≤ n + change) : p + tn ≤ n + tp + change := by
  omega

/-- The number of strict changes of an increasing sequence is bounded
by its last value. -/
theorem change_count (w : ℕ → ℕ) (hw : Monotone w) (m : ℕ) :
    (∑ i ∈ range m, if w i < w (i+1) then 1 else 0) + w 0 ≤ w m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h := hw (Nat.le_succ m)
    change w m ≤ w (m + 1) at h
    change _ ≤ w (m + 1)
    split <;> omega
end Margins

end RandomReconstruction
