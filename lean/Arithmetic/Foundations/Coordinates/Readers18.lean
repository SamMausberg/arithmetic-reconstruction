import Arithmetic.Foundations.Coordinates.Maps18
import Mathlib.Data.Fintype.Sigma

/-!
# Adaptive readers at exact information cost

An address at time t depends only on the earlier symbols. A missing address
is a padded step returning zero, so depth is an upper bound. The transcript
equations are pointwise in the input. They accommodate arbitrary encoders.
-/

namespace Maps18

variable {ι k X : Type*} {Y : ι → Type*}

/-- Every answer, and every pair of distinct answers, can be prescribed. -/
structure Independent (a : ∀ i, X → Y i) : Prop where
  single : ∀ i, Function.Surjective (a i)
  pair : ∀ i j, i ≠ j → ∀ y z, ∃ x, a i x = y ∧ a j x = z

/-- The symbol returned by a real or padded read. -/
def readCell [Zero k] {m : ℕ} (store : Fin m → k) (p : Option (Fin m)) : k :=
  p.elim 0 store

/-- A deterministic adaptive protocol with at most b i reads per answer. -/
structure Scheme (k : Type*) [Zero k] (a : ∀ i, X → Y i) (b : ι → ℕ) (m : ℕ) where
  store : X → Fin m → k
  ask : ∀ i, (Fin (b i) → k) → Fin (b i) → Option (Fin m)
  causal : ∀ i w v t, (∀ s, s < t → w s = v s) → ask i w t = ask i v t
  reply : ∀ i, X → Fin (b i) → k
  run : ∀ i x t, reply i x t = readCell (store x) (ask i (reply i x) t)
  decode : ∀ i, (Fin (b i) → k) → Y i
  correct : ∀ i x, decode i (reply i x) = a i x

namespace Scheme

variable {a : ∀ i, X → Y i} {b : ι → ℕ} {m : ℕ}

def Fixed [Zero k] (r : Scheme k a b m) : Prop := ∀ i w v, r.ask i w = r.ask i v

/-- The run equations determine a unique transcript for any fixed input. -/
theorem unique [Zero k] (r : Scheme k a b m) (i : ι) (x : X) (w : Fin (b i) → k)
    (h : ∀ t, w t = readCell (r.store x) (r.ask i w t)) : w = r.reply i x := by
  funext t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    exact (h t).trans ((congrArg _ (r.causal i w (r.reply i x) t ih)).trans
      (r.run i x t).symm)

/-- Surjectivity alone fills the transcript space at the information bound. -/
theorem decoder_bijective [Zero k] [Finite k] [∀ i, Finite (Y i)]
    (r : Scheme k a b m) (onto : ∀ i, Function.Surjective (a i))
    (tight : ∀ i, Nat.card (Y i) = Nat.card k ^ b i) (i : ι) : Function.Bijective (r.decode i) := by
  letI := Fintype.ofFinite (Y i)
  letI := Fintype.ofFinite (Fin (b i) → k)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro y
    obtain ⟨x, hx⟩ := onto i y
    exact ⟨r.reply i x, (r.correct i x).trans hx⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fun,
        Nat.card_fin, tight]

section Tight

variable [Field k]

variable [Finite k] [∀ i, Finite (Y i)]
  (r : Scheme k a b m) (ha : Independent a)
  (hb : ∀ i, Nat.card (Y i) = Nat.card k ^ b i)

include ha hb in
theorem full (i : ι) : Function.Bijective (r.decode i) := by
  exact r.decoder_bijective ha.single hb i

include ha hb in
theorem realize (i : ι) (w : Fin (b i) → k) : ∃ x, r.reply i x = w := by
  obtain ⟨x, hx⟩ := ha.single i (r.decode i w)
  exact ⟨x, (r.full ha hb i).1 ((r.correct i x).trans hx)⟩

include ha hb in
theorem realize_pair {i j : ι} (hij : i ≠ j) (w : Fin (b i) → k) (v : Fin (b j) → k) :
    ∃ x, r.reply i x = w ∧ r.reply j x = v := by
  obtain ⟨x, hx, hy⟩ := ha.pair i j hij (r.decode i w) (r.decode j v)
  exact ⟨x, (r.full ha hb i).1 ((r.correct i x).trans hx),
    (r.full ha hb j).1 ((r.correct j x).trans hy)⟩

omit [Finite k] [∀ i, Finite (Y i)] in
theorem read_zero_path {i : ι} {x : X} {t : Fin (b i)}
    (h : ∀ s, s < t → r.reply i x s = 0) :
    r.reply i x t = readCell (r.store x) (r.ask i 0 t) := by
  exact (r.run i x t).trans (congrArg _ (r.causal i (r.reply i x) 0 t h))

private def spike (k : Type*) [Field k] {n : ℕ} (t s : Fin n) : k :=
  if s = t then 1 else 0

include ha hb in
theorem real_cell (i : ι) (t : Fin (b i)) : ∃ p, r.ask i 0 t = some p := by
  obtain ⟨x, hx⟩ := r.realize ha hb i (spike k t)
  have he := r.read_zero_path (i := i) (x := x) (t := t)
    (fun s hs => by simp [hx, spike, ne_of_lt hs])
  cases hp : r.ask i 0 t with
  | some p => exact ⟨p, rfl⟩
  | none => simp [hp, hx, spike, readCell] at he

include ha hb in
theorem no_repeat {i : ι} {s t : Fin (b i)} (hst : s < t) : r.ask i 0 s ≠ r.ask i 0 t := by
  intro h
  obtain ⟨x, hx⟩ := r.realize ha hb i (spike k t)
  have hs := r.read_zero_path (i := i) (x := x) (t := s)
    (fun u hu => by simp [hx, spike, ne_of_lt (hu.trans hst)])
  have ht := r.read_zero_path (i := i) (x := x) (t := t)
    (fun u hu => by simp [hx, spike, ne_of_lt hu])
  rw [h] at hs
  have he := hs.trans ht.symm
  simp [hx, spike, ne_of_lt hst] at he

include ha hb in
theorem no_overlap {i j : ι} (hij : i ≠ j) (s : Fin (b i)) (t : Fin (b j)) :
    r.ask i 0 s ≠ r.ask j 0 t := by
  intro h
  obtain ⟨x, hx, hy⟩ := r.realize_pair ha hb hij 0 (spike k t)
  have hs := r.read_zero_path (i := i) (x := x) (t := s)
    (fun _ _ => by simp [hx])
  have ht := r.read_zero_path (i := j) (x := x) (t := t)
    (fun u hu => by simp [hy, spike, ne_of_lt hu])
  rw [h] at hs
  have he := hs.trans ht.symm
  simp [hx, hy, spike] at he

include r ha hb in
/-- Count just the addresses on the all-zero paths. -/
theorem lower [Fintype ι] : (∑ i, b i) ≤ m := by
  choose p hp using r.real_cell ha hb
  let f : (Σ i, Fin (b i)) → Fin m := fun z => p z.1 z.2
  have hf : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have he : r.ask i 0 s = r.ask j 0 t := (hp i s).trans
      ((congrArg some (show p i s = p j t from h)).trans (hp j t).symm)
    by_cases hij : i = j
    · subst j
      rcases lt_trichotomy s t with hst | hst | hst
      · exact (r.no_repeat ha hb hst he).elim
      · subst t
        rfl
      · exact (r.no_repeat ha hb hst he.symm).elim
    · exact (r.no_overlap ha hb hij s t he).elim
  have h := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_sigma] using h

end Tight

/-- Store the answers in separate blocks, using arbitrary alphabet bijections. -/
theorem upper [Field k] [Fintype ι] [Finite k] [∀ i, Finite (Y i)]
    (hb : ∀ i, Nat.card (Y i) = Nat.card k ^ b i) :
    ∃ r : Scheme k a b (∑ i, b i), r.Fixed := by
  have hw (i : ι) : Nonempty (Y i ≃ (Fin (b i) → k)) := by
    apply Finite.card_eq.mp
    rw [hb, Nat.card_fun, Nat.card_fin]
  let w (i : ι) := Classical.choice (hw i)
  obtain ⟨e⟩ : Nonempty ((Σ i, Fin (b i)) ≃ Fin (∑ i, b i)) := by
    apply Finite.card_eq.mp
    simp
  let r : Scheme k a b (∑ i, b i) := {
    store := fun x p => w (e.symm p).1 (a (e.symm p).1 x) (e.symm p).2
    ask := fun i _ t => some (e ⟨i, t⟩)
    causal := fun _ _ _ _ _ => rfl
    reply := fun i x => w i (a i x)
    run := by
      intro i x t
      exact congrArg (fun y : Σ i, Fin (b i) => w y.1 (a y.1 x) y.2)
        (e.symm_apply_apply ⟨i, t⟩).symm
    decode := fun i => (w i).symm
    correct := fun i x => (w i).symm_apply_apply (a i x) }
  exact ⟨r, fun _ _ _ => rfl⟩

end Scheme

/-- Uniform meaning of the minimum for adaptive and fixed-address readers. -/
def Optimal (k : Type*) [Field k] (a : ∀ i, X → Y i) (b : ι → ℕ) (n : ℕ) : Prop :=
  (∃ r : Scheme k a b n, r.Fixed) ∧ (∀ m, Scheme k a b m → n ≤ m)

theorem optimal_independent [Field k] [Finite k] [Fintype ι] [∀ i, Finite (Y i)]
    {a : ∀ i, X → Y i} {b : ι → ℕ} (ha : Independent a)
    (hb : ∀ i, Nat.card (Y i) = Nat.card k ^ b i) :
    Optimal k a b (∑ i, b i) :=
  ⟨Scheme.upper hb, fun _ r => r.lower ha hb⟩

end Maps18
