import Arithmetic.Foundations.Coordinates.Readers18

/-!
# Exact readers depend only on pairs of answers

A decoder with as many transcripts as answers is injective. All inputs
giving one answer therefore prescribe the same symbols on the same cells.
Two such prescriptions agree at every shared address if the answers can
occur together. This proves the extension for any number of readers.
-/

namespace Maps18

variable {ι X Z k : Type*} {Y : ι → Type*}
variable (a : ∀ i, X → Y i)

/-- Diagonal pairs are included, so one reader also makes sense. -/
def Compatible (y : ∀ i, Y i) : Prop :=
  ∀ i j, ∃ x, a i x = y i ∧ a j x = y j

abbrev Completion := {y // Compatible a y}

def coordinate (i : ι) (y : Completion a) : Y i := y.val i

def answers (x : X) : Completion a :=
  ⟨fun i => a i x, fun _ _ => ⟨x, rfl, rfl⟩⟩

theorem compatible_iff (y : ∀ i, Y i) :
    Compatible (coordinate a) y ↔ Compatible a y := by
  constructor
  · intro h i j
    obtain ⟨z, hi, hj⟩ := h i j
    obtain ⟨x, ei, ej⟩ := z.property i j
    exact ⟨x, ei.trans hi, ej.trans hj⟩
  · intro h i j
    obtain ⟨x, hi, hj⟩ := h i j
    exact ⟨answers a x, hi, hj⟩

namespace Scheme

variable {a} [Zero k] {b : ι → ℕ} {m : ℕ}
variable (r : Scheme k a b m)

/-- Run the same readers on a different set of inputs. -/
def restrictInputs (f : Z → X) : Scheme k (fun i z => a i (f z)) b m where
  store z := r.store (f z)
  ask := r.ask
  causal := r.causal
  reply i z := r.reply i (f z)
  run i z := r.run i (f z)
  decode := r.decode
  correct i z := r.correct i (f z)

/-- Realize the specified paths by writing one symbol per occupied address.
Padded reads need no cell and already have the correct reply. -/
private theorem assemble (w : ∀ i, Fin (b i) → k)
    (hp : ∀ i j, ∃ x, r.reply i x = w i ∧ r.reply j x = w j) :
    ∃ store : Fin m → k, ∀ i t, w i t = readCell store (r.ask i (w i) t) := by
  classical
  let used (p : Fin m) := ∃ i t, r.ask i (w i) t = some p
  have pick (p : Fin m) : ∃ v : k, ∀ i t, r.ask i (w i) t = some p → w i t = v := by
    by_cases h : used p
    · obtain ⟨j, s, hs⟩ := h
      refine ⟨w j s, ?_⟩
      intro i t ht
      obtain ⟨x, hi, hj⟩ := hp i j
      have ei := r.run i x t
      have ej := r.run j x s
      rw [hi, ht] at ei
      rw [hj, hs] at ej
      exact ei.trans ej.symm
    · exact ⟨0, fun i t ht => (h ⟨i, t, ht⟩).elim⟩
  choose store written using pick
  refine ⟨store, ?_⟩
  intro i t
  cases h : r.ask i (w i) t with
  | some p => exact written p i t h
  | none =>
    obtain ⟨x, hx, _⟩ := hp i i
    have e := r.run i x t
    rw [hx, h] at e
    exact e

/-- Injective decoders suffice even without finiteness assumptions. -/
theorem extend_of_injective (inj : ∀ i, Function.Injective (r.decode i))
    (c : ∀ i, Z → Y i) (possible : ∀ z, Compatible a (fun i => c i z)) :
    ∃ s : Scheme k c b m, s.ask = r.ask ∧ s.decode = r.decode := by
  choose x hx _ using fun z i => possible z i i
  let w (z : Z) (i : ι) := r.reply i (x z i)
  have hw (z : Z) (i : ι) : r.decode i (w z i) = c i z :=
    (r.correct i (x z i)).trans (hx z i)
  have canStore (z : Z) :
      ∃ u : Fin m → k, ∀ i t, w z i t = readCell u (r.ask i (w z i) t) := by
    apply r.assemble (w z)
    intro i j
    obtain ⟨u, hi, hj⟩ := possible z i j
    exact ⟨u, inj i ((r.correct i u).trans (hi.trans (hw z i).symm)),
      inj j ((r.correct j u).trans (hj.trans (hw z j).symm))⟩
  choose store run using canStore
  exact ⟨⟨store, r.ask, r.causal, fun i z => w z i, fun i z => run z i,
    r.decode, fun i z => hw z i⟩, rfl, rfl⟩

variable [Finite k] [∀ i, Finite (Y i)]
variable (onto : ∀ i, Function.Surjective (a i))
variable (tight : ∀ i, Nat.card (Y i) = Nat.card k ^ b i)

include onto tight in
/-- At every storage size, for adaptive or fixed addresses. -/
theorem pairwise_extension (fixed : Bool) :
    (∃ s : Scheme k a b m, fixed = true → s.Fixed) ↔
    (∃ s : Scheme k (coordinate a) b m, fixed = true → s.Fixed) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, _⟩ := s.extend_of_injective
      (fun i => (s.decoder_bijective onto tight i).1) (coordinate a) (fun z => z.property)
    refine ⟨t, fun h i w v => ?_⟩
    rw [ht]
    exact hs h i w v
  · rintro ⟨s, hs⟩
    exact ⟨s.restrictInputs (answers a), hs⟩

include r onto tight in
/-- Every compatible tuple occupies a different array. -/
theorem compatible_bound [Finite ι] :
    Nat.card (Completion a) ≤ Nat.card k ^ m := by
  obtain ⟨s, _, _⟩ := r.extend_of_injective
    (fun i => (r.decoder_bijective onto tight i).1) (coordinate a) (fun z => z.property)
  have inj : Function.Injective s.store := by
    intro y z h
    apply Subtype.ext
    funext i
    have e := s.unique i z (s.reply i y) (by rw [← h]; exact s.run i y)
    exact (s.correct i y).symm.trans ((congrArg (s.decode i) e).trans (s.correct i z))
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ inj

include r tight in
/-- With all pairs available, every tuple is compatible. Counting those tuples
recovers the independent-reader bound without choosing paths in the decision
trees. The earlier proof in `Scheme.lower` locates the actual disjoint cells. -/
theorem lower_by_completion [Fintype ι] (ha : Independent a) (hq : 1 < Nat.card k) :
    (∑ i, b i) ≤ m := by
  have all (y : ∀ i, Y i) : Compatible a y := by
    intro i j
    by_cases h : i = j
    · subst j
      obtain ⟨x, hx⟩ := ha.single i (y i)
      exact ⟨x, hx, hx⟩
    · exact ha.pair i j h (y i) (y j)
  let e : Completion a ≃ (∀ i, Y i) := ⟨Subtype.val, fun y => ⟨y, all y⟩,
    fun _ => rfl, fun _ => rfl⟩
  have count := r.compatible_bound ha.single tight
  rw [Nat.card_congr e, Nat.card_pi] at count
  simp_rw [tight, Finset.prod_pow_eq_pow_sum] at count
  exact (pow_le_pow_iff_right₀ hq).mp count

end Scheme
end Maps18
