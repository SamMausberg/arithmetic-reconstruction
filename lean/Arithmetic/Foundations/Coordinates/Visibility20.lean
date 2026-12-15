import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Filter

/-!
# Recovering the number of positive Smith orders

For the triples in Paper CF, Theorem 5 identifies the possible lists of
positive orders, in the finite-cost case, with the multisets `Fits n` below.
This file begins with that numerical class. The observations are individual
multiplicities. The excess is the cardinality of the multiset.
-/

namespace Visibility20
open Multiset

/-- Dimension consumed by the positive orders. -/
def weight (s : Multiset ℕ) : ℕ := (s.map (fun a => 3 * a - 1)).sum

def Fits (n : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ a ∈ s, 2 ≤ a) ∧ weight s ≤ n

variable {n d e r : ℕ} {s t v : Multiset ℕ}

theorem weight_add (s t : Multiset ℕ) :
    weight (s + t) = weight s + weight t := by
  simp only [weight, map_add, sum_add]

theorem weight_copies (r e : ℕ) :
    weight (replicate r e) = r * (3 * e - 1) := by
  simp [weight]

theorem weight_lb (h : ∀ a ∈ s, e ≤ a) :
    s.card * (3 * e - 1) ≤ weight s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (mem_cons_self a s)
    have hs := ih (fun b hb => h b (mem_cons_of_mem hb))
    simp only [weight, map_cons, sum_cons, card_cons, Nat.succ_mul] at hs ⊢
    omega

theorem entry_lb (ha : e ∈ s) : 3 * e - 1 ≤ weight s := by
  obtain ⟨t, rfl⟩ := exists_cons_of_mem ha
  simp only [weight, map_cons, sum_cons]
  omega

theorem excess_bound (h : Fits n s) : s.card ≤ n / 5 := by
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr ((weight_lb h.1).trans h.2)

theorem order_bound (h : Fits n s) (he : e ∈ s) : e ≤ (n + 1) / 3 := by
  have := (entry_lb he).trans h.2
  omega

variable {ask : ℕ → Prop} [DecidablePred ask]

/-- Filtering records precisely the multiplicities at the queried orders. -/
theorem observed_eq :
    s.filter ask = t.filter ask ↔ ∀ a, ask a → s.count a = t.count a := by
  rw [Multiset.ext]
  simp only [count_filter]
  constructor
  · intro h a ha
    simpa only [if_pos ha] using h a
  · intro h a
    by_cases ha : ask a
    · simp only [if_pos ha, h a ha]
    · simp only [if_neg ha]

theorem observed_fits (hs : Fits n s) (ask : ℕ → Prop) [DecidablePred ask] :
    Fits n (s.filter ask) := by
  refine ⟨fun a ha => hs.1 a (mem_filter.mp ha).1, ?_⟩
  have h := congrArg weight (filter_add_not ask s)
  rw [weight_add] at h
  have := hs.2
  omega

/-- Realization of a hidden part of given length by repeating one order. -/
theorem append_unobserved (hv : Fits n v) (hv' : v.filter ask = v)
    (he : 2 ≤ e) (hmiss : ¬ask e) (hr : weight v + r * (3 * e - 1) ≤ n) :
    Fits n (v + replicate r e) ∧
    (v + replicate r e).filter ask = v ∧ (v + replicate r e).card = v.card + r := by
  have hzero : (replicate r e).filter ask = 0 := by
    refine filter_eq_nil.mpr ?_
    intro a ha
    rw [(mem_replicate.mp ha).2]
    exact hmiss
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rcases mem_add.mp ha with ha | ha
    · exact hv.1 a ha
    · rwa [(mem_replicate.mp ha).2]
  · rwa [weight_add, weight_copies]
  · rw [filter_add, hv', hzero, add_zero]
  · rw [card_add, card_replicate]

/-- A set of queries may have gaps. Only the first unqueried admissible
order matters for the range of possible excesses. -/
theorem completion_iff (hv : Fits n v) (hv' : v.filter ask = v)
    (he : 2 ≤ e) (hmiss : ¬ask e) (hfirst : ∀ a, 2 ≤ a → ¬ask a → e ≤ a) :
    (∃ s, Fits n s ∧ s.filter ask = v ∧ s.card = v.card + r) ↔
      r ≤ (n - weight v) / (3 * e - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 3 * e - 1)]
  constructor
  · rintro ⟨s, hs, hseen, hc⟩
    let t := s.filter (fun a => ¬ask a)
    have split : v + t = s := by rw [← hseen]; exact filter_add_not ask s
    have ht : t.card = r := by
      rw [← split, card_add] at hc
      exact Nat.add_left_cancel hc
    have lower : ∀ a ∈ t, e ≤ a := by
      intro a ha
      obtain ⟨ha', hna⟩ := mem_filter.mp ha
      exact hfirst a (hs.1 a ha') hna
    have h := weight_lb lower
    rw [ht] at h
    have budget := hs.2
    rw [← split, weight_add] at budget
    omega
  · intro hr
    have := hv.2
    exact ⟨_, append_unobserved hv hv' he hmiss (r := r) (by omega)⟩

theorem depth_completion_iff (hd : 1 ≤ d) (hv : Fits n v)
    (hv' : ∀ a ∈ v, a ≤ d) :
    (∃ s, Fits n s ∧ s.filter (· ≤ d) = v ∧ s.card = v.card + r) ↔
    r ≤ (n - weight v) / (3 * d + 2) := by
  have he : 2 ≤ d + 1 := by omega
  have h : 3 * (d + 1) - 1 = 3 * d + 2 := by omega
  rw [← h]
  exact completion_iff (ask := (· ≤ d)) hv (filter_eq_self.mpr hv') he
    (by omega) (fun a _ ha => by omega)

/-- If the excess is determined, then the entire multiset is determined.
An unseen order could otherwise be dropped at no cost to the observations. -/
theorem stopping_iff (hv : Fits n v) (hv' : v.filter ask = v) :
    (∀ s, Fits n s → s.filter ask = v → s.card = v.card) ↔
    (∀ a, 2 ≤ a → weight v + (3 * a - 1) ≤ n → ask a) := by
  constructor
  · intro h a ha hbudget
    by_contra hna
    have hbudget' : weight v + 1 * (3 * a - 1) ≤ n := by simpa using hbudget
    obtain ⟨hs, hseen, hc⟩ := append_unobserved hv hv' ha hna hbudget'
    have := h _ hs hseen
    omega
  · intro h s hs hseen
    have split := filter_add_not ask s
    rw [hseen] at split
    have zero : s.filter (fun a => ¬ask a) = 0 := by
      apply filter_eq_nil.mpr
      intro a ha hna
      have w := entry_lb (mem_filter_of_mem (p := fun a => ¬ask a) ha hna)
      have budget := hs.2
      rw [← split, weight_add] at budget
      exact hna (h a (hs.1 a ha) (by omega))
    rw [zero, add_zero] at split
    rw [split]

/-- A query set determines the excess at a given input when the result is
the same on every admissible profile giving the same answers. -/
def Determines (n : ℕ) (ask : ℕ → Prop) (s : Multiset ℕ) : Prop :=
  ∀ t : Multiset ℕ, Fits n t → (∀ a, ask a → s.count a = t.count a) → t.card = s.card

/-- The least determining set consists of the support and all orders
affordable with the unused part of the *actual* budget. -/
theorem determines_iff (hs : Fits n s) :
    Determines n ask s ↔
    ∀ a, a ∈ s ∨ (2 ≤ a ∧ weight s + (3 * a - 1) ≤ n) → ask a := by
  constructor
  · intro h
    let w := s.filter ask
    have hw : w.filter ask = w :=
      filter_eq_self.mpr fun _ ha => (mem_filter.mp ha).2
    have same := h w (observed_fits hs ask) (observed_eq.mp hw.symm)
    have split : w + s.filter (fun a => ¬ask a) = s := filter_add_not ask s
    have hc := congrArg Multiset.card split
    rw [card_add] at hc
    have hz : (s.filter (fun a => ¬ask a)).card = 0 := by omega
    rw [card_eq_zero.mp hz, add_zero] at split
    have visible : s.filter ask = s := split
    have st := (stopping_iff hs visible).mp (by
      intro t ht eq
      exact h _ ht (observed_eq.mp (visible.trans eq.symm)))
    rintro a (ha | ⟨ha, hb⟩)
    · exact filter_eq_self.mp visible a ha
    · exact st a ha hb
  · intro h t ht matchCounts
    have visible : s.filter ask = s :=
      filter_eq_self.mpr fun a ha => h a (.inl ha)
    exact (stopping_iff hs visible).mpr (fun a ha hb => h a (.inr ⟨ha, hb⟩))
      t ht ((observed_eq.mpr matchCounts).symm.trans visible)

/-- Uniform depth is sharp, including at small ambient dimensions. -/
theorem uniform_depth_iff (hd : 1 ≤ d) :
    (∀ s, Fits n s → Determines n (· ≤ d) s) ↔ (n + 1) / 3 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    have hzero : Fits n 0 := by simp [Fits, weight]
    have hq := (determines_iff (ask := (· ≤ d)) hzero).mp (h 0 hzero)
    have hbudget : weight 0 + (3 * (d + 1) - 1) ≤ n := by
      simp only [weight, map_zero, sum_zero]
      omega
    exact Nat.not_succ_le_self d (hq (d + 1) (.inr ⟨by omega, hbudget⟩))
  · intro h s hs
    apply (determines_iff (ask := (· ≤ d)) hs).mpr
    rintro a (ha | ⟨_, hb⟩)
    · exact le_trans (order_bound hs ha) h
    · omega

/-- A deterministic algorithm asking individual multiplicities, with
later queries allowed to depend on earlier answers. -/
inductive Tree where
  | done (answer : ℕ)
  | query (order : ℕ) (next : ℕ → Tree)

namespace Tree

def value : Tree → Multiset ℕ → ℕ
  | .done answer, _ => answer
  | .query a next, s => (next (s.count a)).value s

def path : Tree → Multiset ℕ → List ℕ
  | .done _, _ => []
  | .query a next, s => a :: (next (s.count a)).path s

def Exact (T : Tree) (n : ℕ) : Prop := ∀ s, Fits n s → T.value s = s.card

theorem replay (T : Tree)
    (h : ∀ a ∈ T.path s, s.count a = t.count a) : T.value s = T.value t := by
  induction T with
  | done => rfl
  | query a next ih =>
    have ha := h a (List.mem_cons_self ..)
    rw [value, value, ← ha]
    exact ih (s.count a) (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem path_determines {T : Tree} (hT : T.Exact n) (hs : Fits n s) :
    Determines n (· ∈ T.path s) s := by
  intro t ht h
  rw [← hT s hs, ← hT t ht]
  exact (replay T h).symm

/-- Every exact algorithm must make each of these queries on this very input. -/
theorem forced {T : Tree} (hT : T.Exact n) (hs : Fits n s) (a : ℕ)
    (ha : a ∈ s ∨ (2 ≤ a ∧ weight s + (3 * a - 1) ≤ n)) : a ∈ T.path s :=
  (determines_iff (ask := (· ∈ T.path s)) hs).mp (path_determines hT hs) a ha

def orders (n : ℕ) : List ℕ := List.range' 2 ((n + 1) / 3 - 1)

/-- The empty profile forces a query at every feasible positive order. -/
theorem lower_bound {T : Tree} (hT : T.Exact n) :
    (n + 1) / 3 - 1 ≤ (T.path 0).length := by
  have hzero : Fits n 0 := by simp [Fits, weight]
  have subset : orders n ⊆ T.path 0 := by
    intro a ha
    obtain ⟨ha, hupper⟩ := List.mem_range'_1.mp ha
    apply forced hT hzero a
    right
    refine ⟨ha, ?_⟩
    simp only [weight, map_zero, sum_zero]
    omega
  have nd : (orders n).Nodup := List.nodup_range'
  simpa only [orders, List.length_range'] using (nd.subperm subset).length_le

/-- Ask a fixed list of orders, adding each answer to an accumulator. -/
def scan : List ℕ → ℕ → Tree
  | [], z => .done z
  | a :: l, z => .query a (fun b => scan l (z + b))

theorem scan_path (l : List ℕ) (z : ℕ) :
    (scan l z).path s = l := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih => rw [scan, path, ih]

private theorem card_step {l : List ℕ} {a : ℕ} (ha : a ∉ l) :
    (s.filter (· ∈ a :: l)).card = s.count a + (s.filter (· ∈ l)).card := by
  have h := filter_add_filter (· = a) (· ∈ l) s
  have hz : s.filter (fun b => b = a ∧ b ∈ l) = 0 := by
    refine filter_eq_nil.mpr ?_
    rintro b _ ⟨rfl, hb⟩
    exact ha hb
  have hp : s.filter (fun b => b = a ∨ b ∈ l) = s.filter (· ∈ a :: l) :=
    filter_congr (fun _ _ => List.mem_cons.symm)
  rw [hp, hz, add_zero, filter_eq'] at h
  rw [← h, card_add, card_replicate]

theorem scan_value {l : List ℕ} (hl : l.Nodup) (z : ℕ) :
    (scan l z).value s = z + (s.filter (· ∈ l)).card := by
  induction l generalizing z with
  | nil => simp [scan, value]
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    rw [scan, value, ih h.2, card_step h.1, Nat.add_assoc]

theorem upper_bound (n : ℕ) :
    (scan (orders n) 0).Exact n ∧
      ∀ s, ((scan (orders n) 0).path s).length = (n + 1) / 3 - 1 := by
  constructor
  · intro s hs
    have h : s.filter (· ∈ orders n) = s := by
      refine filter_eq_self.mpr ?_
      intro a ha
      have lower := hs.1 a ha
      have upper := order_bound hs ha
      apply List.mem_range'_1.mpr
      omega
    have nd : (orders n).Nodup := List.nodup_range'
    rw [scan_value nd, h, zero_add]
  · intro s
    rw [scan_path, orders, List.length_range']

/-- Matching the first k answers forces the same next query, if it exists. -/
theorem prefix_lower (T : Tree) {k : ℕ} (hlen : k < (T.path s).length)
    (hsame : ∀ a ∈ (T.path s).take k, s.count a = t.count a) :
    k < (T.path t).length := by
  induction T generalizing k with
  | done => simp [path] at hlen
  | query a next ih =>
    cases k with
    | zero => simp [path]
    | succ k =>
      rw [path, List.take_succ_cons] at hsame
      have ha := hsame a (List.mem_cons_self ..)
      rw [path, List.length_cons] at hlen
      rw [path, List.length_cons, ← ha]
      exact Nat.succ_lt_succ (ih _ (Nat.lt_of_succ_lt_succ hlen)
        (fun b hb => hsame b (List.mem_cons_of_mem _ hb)))

/-- These r profiles have disjoint supports and use exactly 6r+7 dimensions. -/
def pair (r j : ℕ) : Multiset ℕ := (j + 2) ::ₘ {2 * r + 1 - j}

theorem pair_certificate {j : ℕ} (hj : j < r) :
    Fits (6 * r + 7) (pair r j) ∧
    (pair r j).card = 2 ∧ j + 2 < 2 * r + 1 - j ∧
    (Determines (6 * r + 7) ask (pair r j) ↔ ask (j + 2) ∧ ask (2 * r + 1 - j)) := by
  have hw : weight (pair r j) = 6 * r + 7 := by
    simp only [weight, pair, map_cons, map_singleton, sum_cons, sum_singleton]
    omega
  have hf : Fits (6 * r + 7) (pair r j) := by
    refine ⟨?_, hw.le⟩
    intro a ha
    simp only [pair, mem_cons, mem_singleton] at ha
    omega
  refine ⟨hf, by simp [pair], by omega, ?_⟩
  rw [determines_iff hf, hw]
  simp only [pair, mem_cons, mem_singleton]
  constructor
  · intro h
    exact ⟨h _ (.inl (.inl rfl)), h _ (.inl (.inr rfl))⟩
  · rintro ⟨h₁, h₂⟩ a ((rfl | rfl) | ⟨ha, hb⟩)
    · exact h₁
    · exact h₂
    · omega

/-- A query hits at most one pair. -/
private def pairIndex (r a : ℕ) : ℕ :=
  if a ≤ r + 1 then a - 2 else 2 * r + 1 - a

private theorem hits_pair {j a : ℕ} (hj : j < r) (ha : a ∈ pair r j) :
    pairIndex r a = j := by
  simp only [pair, mem_cons, mem_singleton] at ha
  unfold pairIndex
  split <;> omega

/-- Fewer than r queries leave at least one pair untouched. -/
private theorem untouched (l : List ℕ) (hl : l.length < r) :
    ∃ j < r, ∀ a ∈ l, a ∉ pair r j := by
  have h : ¬List.range r ⊆ l.map (pairIndex r) := by
    intro subset
    have hle := (List.nodup_range.subperm subset).length_le
    rw [List.length_range, List.length_map] at hle
    omega
  by_contra absent
  apply h
  intro j hj
  have hj' := List.mem_range.mp hj
  by_contra hmiss
  apply absent
  refine ⟨j, hj', ?_⟩
  intro a ha hit
  apply hmiss
  rw [← hits_pair hj' hit]
  exact List.mem_map_of_mem ha

/-- Every exact algorithm takes at least r queries on some input for which
the least determining set has size two. -/
theorem certificate_gap {T : Tree} (hr : 0 < r) (hT : T.Exact (6 * r + 7)) :
    ∃ j < r, r ≤ (T.path (pair r j)).length := by
  have hzero := lower_bound hT
  obtain ⟨j, hj, hmiss⟩ := untouched ((T.path 0).take (r - 1))
    (lt_of_le_of_lt (List.length_take_le _ _) (by omega : r - 1 < r))
  have bound : r - 1 < (T.path 0).length := by omega
  have same : ∀ a ∈ (T.path 0).take (r - 1), (0 : Multiset ℕ).count a = (pair r j).count a := by
    intro a ha
    rw [count_zero, count_eq_zero.mpr (hmiss a ha)]
  have strict := prefix_lower T bound same
  exact ⟨j, hj, by omega⟩

end Tree
end Visibility20
