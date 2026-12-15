import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
The shared-permission proof in "One identity and many separate proofs".
A proof may reuse any earlier line. The resulting circuit has exactly one
position per line, allowing constants, projections and copies as free positions.
The final hypothesis in the interpolation theorem says that every division
has a certificate on at least one side. It is where elimination is used.
-/

namespace Joint16

variable {X Y I : Type*}

structure Box (X Y : Type*) where
  rows : Set X
  cols : Set Y

def cover (R A B : Box X Y) : Prop :=
  ∀ x ∈ R.rows, ∀ y ∈ R.cols,
     (x ∈ A.rows ∧ y ∈ A.cols) ∨ (x ∈ B.rows ∧ y ∈ B.cols)

lemma row_or_col {R A B : Box X Y} (h : cover R A B) :
    (R.rows ⊆ A.rows ∧ R.cols ⊆ A.cols) ∨
    (R.rows ⊆ B.rows ∧ R.cols ⊆ B.cols) ∨
    (R.rows ⊆ A.rows ∧ R.rows ⊆ B.rows ∧ R.cols ⊆ A.cols ∪ B.cols) ∨
    (R.cols ⊆ A.cols ∧ R.cols ⊆ B.cols ∧ R.rows ⊆ A.rows ∪ B.rows) ∨
    R.rows = ∅ ∨ R.cols = ∅ := by
  by_cases er : R.rows = ∅
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl er))))
  by_cases ec : R.cols = ∅
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ec))))
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr er
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr ec
  have u : R.cols ⊆ A.cols ∪ B.cols := fun b hb =>
    (h x hx b hb).imp And.right And.right
  have v : R.rows ⊆ A.rows ∪ B.rows := fun a ha =>
    (h a ha y hy).imp And.left And.left
  have a : R.rows ⊆ A.rows ∨ R.cols ⊆ B.cols := by
    by_cases ha : R.rows ⊆ A.rows
    · exact Or.inl ha
    obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp ha
    exact Or.inr fun b hb => ((h w hw b hb).resolve_left (fun z => hw' z.1)).2
  have b : R.rows ⊆ B.rows ∨ R.cols ⊆ A.cols := by
    by_cases hb : R.rows ⊆ B.rows
    · exact Or.inl hb
    obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp hb
    exact Or.inr fun c hc => ((h w hw c hc).resolve_right (fun z => hw' z.1)).2
  rcases a with a|a <;> rcases b with b|b
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,u⟩))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr (Or.inl ⟨b,a⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,a,v⟩)))

abbrev Test (I : Type*) := Set I → Prop

inductive Gate (C : ℕ → Test I) (n : ℕ) : Test I → Prop
| yes : Gate C n (fun _ => True)
| no : Gate C n (fun _ => False)
| input (i : I) : Gate C n (fun S => i ∈ S)
| copy (j) (_ : j < n) : Gate C n (C j)
| both (j k) (_ : j < n) (_ : k < n) : Gate C n (fun S => C j S ∧ C k S)
| either (j k) (_ : j < n) (_ : k < n) : Gate C n (fun S => C j S ∨ C k S)

theorem prior {C C' : ℕ → Test I} {n : ℕ}
    (eq : ∀ j < n, C j = C' j) {p : Test I} (h : Gate C n p) :
    Gate C' n p := by
  cases h with
  | yes => exact .yes
  | no => exact .no
  | input i => exact .input i
  | copy j hj => rw [eq j hj]; exact .copy j hj
  | both j k hj hk => rw [eq j hj, eq k hk]; exact .both j k hj hk
  | either j k hj hk => rw [eq j hj, eq k hk]; exact .either j k hj hk

variable (left : X → Set I) (right : Y → Set I) (P : ℕ → Box X Y)

def separates (R : Box X Y) (p : Test I) : Prop :=
  (∀ x ∈ R.rows, p (left x)) ∧ (∀ y ∈ R.cols, ¬p (right y)ᶜ)

def derivable (n : ℕ) : Prop :=
  (∃ i, ∀ x ∈ (P n).rows, ∀ y ∈ (P n).cols, i ∈ left x ∧ i ∈ right y) ∨
  (∃ j < n, ∃ k < n, cover (P n) (P j) (P k))

theorem step (C : ℕ → Test I) (n : ℕ)
    (old : ∀ j < n, separates left right (P j) (C j))
    (h : derivable left right P n) :
    ∃ p, Gate C n p ∧ separates left right (P n) p := by
  by_cases er : (P n).rows = ∅
  · exact ⟨_, .no, by simp [separates, er]⟩
  by_cases ec : (P n).cols = ∅
  · exact ⟨_, .yes, by simp [separates, ec]⟩
  rcases h with ⟨i, hi⟩|⟨j,hj,k,hk,hh⟩
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr er
    obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr ec
    exact ⟨_, .input i, fun a ha => (hi a ha y hy).1,
      fun b hb h' => h' (hi x hx b hb).2⟩
  obtain ⟨a,b⟩ := old j hj
  obtain ⟨c,d⟩ := old k hk
  rcases row_or_col hh with ⟨u,v⟩|⟨u,v⟩|⟨u,v,w⟩|⟨u,v,w⟩|e|e
  · exact ⟨_, .copy j hj, fun x hx => a x (u hx), fun y hy => b y (v hy)⟩
  · exact ⟨_, .copy k hk, fun x hx => c x (u hx), fun y hy => d y (v hy)⟩
  · refine ⟨_, .both j k hj hk, fun x hx => ⟨a x (u hx),c x (v hx)⟩, ?_⟩
    intro y hy f
    exact (w hy).elim (fun z => b y z f.1) (fun z => d y z f.2)
  · refine ⟨_, .either j k hj hk, ?_, fun y hy => ?_⟩
    · intro x hx
      exact (w hx).imp (a x) (c x)
    · exact fun h' => h'.elim (b y (u hy)) (d y (v hy))
  · exact (er e).elim
  · exact (ec e).elim

theorem assemble (n : ℕ) (proof : ∀ j < n, derivable left right P j) :
    ∃ C : ℕ → Test I, ∀ j < n,
      Gate C j (C j) ∧ separates left right (P j) (C j) := by
  induction n with
  | zero => exact ⟨fun _ _ => False, by simp⟩
  | succ n ih =>
    obtain ⟨C,old⟩ := ih fun j hj => proof j (by omega)
    obtain ⟨p, hp, hs⟩ := step left right P C n
      (fun j hj => (old j hj).2) (proof n (by omega))
    let D : ℕ → Test I := fun j => if j = n then p else C j
    have eq : ∀ j < n, C j = D j := fun j hj => by simp [D, ne_of_lt hj]
    refine ⟨D, fun j hj => ?_⟩
    by_cases e : j = n
    · subst j
      rw [show D n = p from if_pos rfl]
      exact ⟨prior eq hp, hs⟩
    have lt : j < n := by omega
    rw [← eq j lt]
    exact ⟨prior (fun k hk => eq k (by omega)) (old j lt).1, (old j lt).2⟩

theorem interpolation (n : ℕ) (proof : ∀ j ≤ n, derivable left right P j)
    (full : (P n).rows = Set.univ ∧ (P n).cols = Set.univ)
    (alternative : ∀ S, (∃ x, left x ⊆ S) ∨ (∃ y, right y ⊆ Sᶜ)) :
    ∃ C : ℕ → Test I, (∀ j ≤ n, Gate C j (C j)) ∧
      ∀ S, C n S ↔ ∃ x, left x ⊆ S := by
  obtain ⟨C,valid⟩ := assemble left right P (n+1) fun j hj => proof j (by omega)
  have inc : ∀ j ≤ n, Monotone (C j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have g := (valid j (by omega)).1
      generalize hd : C j = f at g ⊢
      cases g with
      | yes => exact fun _ _ _ _ => trivial
      | no => exact fun _ _ _ h => h
      | input i => exact fun _ _ h t => h t
      | copy l hl => exact ih l hl (by omega)
      | both l m hl hm =>
        exact fun _ _ h t => ⟨ih l hl (by omega) h t.1, ih m hm (by omega) h t.2⟩
      | either l m hl hm =>
        exact fun _ _ h t => t.imp (ih l hl (by omega) h) (ih m hm (by omega) h)
  obtain ⟨a,b⟩ := (valid n (by omega)).2
  refine ⟨C, fun j hj => (valid j (by omega)).1, fun S => ⟨fun h => ?_, ?_⟩⟩
  · rcases alternative S with hx | ⟨y, hy⟩
    · exact hx
    have sub : S ⊆ (right y)ᶜ := fun i hi t => hy t hi
    exact (b y (by simp [full.2]) (inc n le_rfl sub h)).elim
  · rintro ⟨x,hx⟩
    exact inc n le_rfl hx (a x (by simp [full.1]))

end Joint16
