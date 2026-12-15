import Arithmetic.Rank.Decidability.RankSigmaLoop

/-!
Correctness of bounded iteration including the completion bit.
-/
namespace RankUniversal.Box
noncomputable section

variable {α : Type}

namespace Loop
variable (b : Box (Args α)) (x : Args α → ℕ)

def At (j n i a : ℕ) (s : b.Reg → ℕ) :=
  (loop b).trace x j = state b n i a 0 s ∧
    ∀ t < j, (loop b).trace x t (loop b).done = 0

theorem seed_at : At b x 1 (x none) 0 (x (some none)) 0 := by
  refine ⟨seed b x,?_⟩
  rintro (_|j) h
  · rfl
  · omega

variable {b x} {j n i a : ℕ} {s : b.Reg → ℕ}

theorem At.silent (h : At b x j n i a s) : ∀ t < j+1, (loop b).trace x t (loop b).done = 0 := by
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht|rfl
  · exact h.2 _ ht
  · rw [h.1]; rfl

theorem At.work (h : At b x j (n+1) i a s) (hs : s b.done = 0) :
    At b x (j+1) (n+1) i a (b.step (args i a (params x)) s) := by
  refine ⟨?_,h.silent⟩
  rw [trace_succ,h.1,Loop.work b x n i a s hs]

theorem At.reset (h : At b x j (n+1) i a s) (hs : s b.done ≠ 0) :
    At b x (j+1) n (i+1) (s b.answer) 0 := by
  refine ⟨?_,h.silent⟩
  rw [trace_succ,h.1,Loop.reset b x n i a s hs]

theorem At.finished (h : At b x j 0 i a 0) :
    ∀ t ≥ j+1, (loop b).trace x t = state b 0 i a 1 0 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rw [trace_succ,h.1,finish]
  | succ t _ ih => rw [trace_succ,ih,finish]

variable {g : (Args α → ℕ) → ℕ}

theorem At.next (h : At b x j (n+1) i a 0) (hb : b.Computes g) :
    ∃ u, At b x u n (i+1) (g (args i a (params x))) 0 := by
  let y := args i a (params x)
  obtain ⟨m,hm,hm'⟩ := hb y
  have hs (t : ℕ) (ht : t ≤ m) : At b x (j+t) (n+1) i a (b.trace y t) := by
    induction t with
    | zero => exact h
    | succ t ih =>
      exact (ih (by omega)).work (hm _ ht)
  obtain ⟨hd,ha⟩ := hm' m le_rfl
  have hr := (hs m le_rfl).reset hd
  rw [ha] at hr
  exact ⟨_,hr⟩

theorem terminal (hb : b.Computes g)
    (h : At b x j n i (recurse g x i) 0) :
    ∃ u, At b x u 0 (i+n) (recurse g x (i+n)) 0 := by
  induction n generalizing j i with
  | zero => exact ⟨j,h⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := h.next hb
    rw [show i+(n+1) = i+1+n by omega]
    exact ih (j := u) (i := i+1) hu

theorem computes (hb : b.Computes g) : (loop b).Computes (iterated g) := by
  intro x
  obtain ⟨u,hu⟩ := terminal hb (j := 1) (i := 0) (x := x) (n := x none) (seed_at b x)
  rw [zero_add] at hu
  refine ⟨u+1,hu.silent,?_⟩
  intro t ht
  rw [hu.finished t ht]
  exact ⟨Nat.one_ne_zero,rfl⟩

end Loop

theorem Realizes.iterate {g : (Args α → ℕ) → ℕ} (h : Realizes g) :
    Realizes (iterated g) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨Loop.loop b,Loop.computes hb⟩

end
end RankUniversal.Box
