import Arithmetic.Rank.Machines.RankClockCodes
import Arithmetic.Rank.Machines.RankClockSystem

/-!
Construct every equation of a finite prefix using two independent
coordinate labelings of a single finite space.
-/
namespace RankClock
open LinearMap Module
noncomputable section
namespace Layout
variable {K I : Type*} [Field K] (l : Layout I)

theorem dup_val {Y : Type*} (p : I → Option ℕ) (f : Option ℕ → Y) (i : I ⊕ I) :
    Sum.elim (f ∘ p) (f ∘ p) i = f (twice p i) := by
  cases i <;> rfl

omit [Field K] in
theorem clock_route (f g : Option ℕ → K)
    (h : ∀ j, f (some (j+1)) = g (some j)) (z : Index (twice (earlier ∘ l.p))) :
    Sum.elim (f ∘ l.p) (f ∘ l.p) (source _ z) = (g ∘ l.p) (l.clock.dst z) := by
  have hs : earlier (twice l.p (source _ z)) = some z.1 :=
    (dup_val _ earlier _).symm.trans (source_label z)
  rw [dup_val, (earlier_iff _ _).mp hs, Function.comp_apply,l.clock.label]
  exact h _

theorem pull_clock (f g : Option ℕ → K)
    (h : ∀ j, f (some (j+1)) = g (some j)) (x : I → K) :
    ((diag (f ∘ l.p)).prodMap (diag (f ∘ l.p))) (splitPair (l.clock.pull x)) =
      splitPair (l.clock.pull (diag (g ∘ l.p) x)) := by
  rw [← l.clock.pull_diag _ _ (l.clock_route f g h)]
  rfl

theorem push_clock (x y : I → K) :
    diag (timeVal ∘ l.p) (l.clock.push (joinPair (x,y))) + l.clock.push (joinPair (x,y)) =
      l.clock.push (joinPair (diag (timeVal ∘ l.p) x,diag (timeVal ∘ l.p) y)) := by
  rw [tick_clock,join_diag,l.clock.push_diag _ _ (l.clock_route _ _ time_step)]

theorem active_clock (x y : I → K) :
    diag (mask l.p) (l.clock.push (joinPair (x,y))) = l.clock.push (joinPair (x,y)) := by
  apply l.clock.support
  intro z
  simp [mask,l.clock.label z]

theorem read_route (j : ℕ) (i : I ⊕ I)
    (hi : Sum.elim (emitting ∘ l.p) (earlier ∘ l.q) i = some j) :
    Sum.elim (timeVal ∘ l.p) (minusTime ∘ l.q) i = (j:K) ∧
    Sum.elim (mask l.p) (fun _ => (1:K)) i = 1 ∧
    Sum.elim (bitVal ∘ l.p) (fun _ => (1:K)) i = 1 ∧
    Sum.elim (fun _ => (1:K)) (mask l.q) i = 1 := by
  cases i with
  | inl x =>
    change emitting (l.p x) = some j at hi
    obtain ⟨hx,hv⟩ := (emitting_iff _ _).mp hi
    simp [hx,timeVal,mask,bitVal,hv]
  | inr y =>
    change earlier (l.q y) = some j at hi
    have hy := (earlier_iff _ _).mp hi
    simp [hy,timeVal,minusTime,mask]

def readMap : End K ((I → K) × (I → K)) :=
  splitPair.comp (l.read.push.comp joinPair)

def readBack : End K ((I → K) × (I → K)) :=
  splitPair.comp (l.read.pull.comp joinPair)

theorem read_undo (x y : I → K) : l.readBack (l.readMap (x,y)) =
    (diag (mask l.q) x,diag (mask l.q) y) := by
  simp only [readBack,readMap,comp_apply,join_split]
  exact same_slots _ _ _

theorem read_support (x y : I → K) :
    diag (mask l.p) (l.readMap (x,y)).1 = (l.readMap (x,y)).1 ∧
    diag (bitVal ∘ l.p) (l.readMap (x,y)).1 = (l.readMap (x,y)).1 ∧
    diag (mask l.q) (l.readMap (x,y)).2 = (l.readMap (x,y)).2 := by
  have h₁ := l.read.support (Sum.elim (mask l.p) (fun _ => (1:K)))
    (fun z => (l.read_route (K := K) _ _ (l.read.label z)).2.1) (joinPair (x,y))
  have h₂ := l.read.support (Sum.elim (bitVal ∘ l.p) (fun _ => (1:K)))
    (fun z => (l.read_route (K := K) _ _ (l.read.label z)).2.2.1) (joinPair (x,y))
  have h₃ := l.read.support (Sum.elim (fun _ => (1:K)) (mask l.q))
    (fun z => (l.read_route (K := K) _ _ (l.read.label z)).2.2.2) (joinPair (x,y))
  exact ⟨congrArg (fun w => (splitPair w).1) h₁,
    congrArg (fun w => (splitPair w).1) h₂,congrArg (fun w => (splitPair w).2) h₃⟩

theorem read_clock (x y : I → K) :
    (diag (timeVal ∘ l.p) (l.readMap (x,y)).1,
     diag (timeVal ∘ l.q) (l.readMap (x,y)).2 - (l.readMap (x,y)).2) =
      l.readMap (diag (timeVal ∘ l.q) x,diag (timeVal ∘ l.q) y) := by
  have h (z : Index (twice l.q)) :
      Sum.elim (timeVal ∘ l.q) (timeVal ∘ l.q) (source _ z) =
      ((Sum.elim (timeVal ∘ l.p) (minusTime ∘ l.q) (l.read.dst z)) : K) := by
    rw [dup_val,source_label z,(l.read_route (K := K) _ _ (l.read.label z)).1]
    rfl
  rw [tick_reverse]
  simp only [readMap,comp_apply,join_diag,← l.read.push_diag _ _ h,split_diag]

variable [CharZero K]

def system (l : Layout I) : System K (I → K) where
  G := ⊤
  A := diag (mask l.p)
  P := diag (mask (starting ∘ l.p))
  H := diag (timeVal ∘ l.p)
  Z := diag (fun i => (timeVal (l.p i))⁻¹)
  S := l.start.push.comp joinPair
  S' := splitPair.comp l.start.pull
  U := l.clock.push.comp joinPair
  J := splitPair.comp l.clock.pull
  X := diag (countVal ∘ l.p)
  B := diag (indexVal ∘ l.p)
  C := diag (fun i => (countVal (l.p i))⁻¹)
  Q := diag (bitVal ∘ l.p)
  D := diag (mask l.q)
  L := diag (timeVal ∘ l.q)
  R := l.readMap
  M := l.readBack
  kill x _ := kill_code _ x
  detect x _ := detect_clock _ x
  start x _ y _ := same_slots _ x y
  undo x _ y _ := by
    rw [mask_diff,mask_diff]
    exact same_slots _ x y
  active x _ y _ := l.active_clock x y
  clock x _ y _ := l.push_clock x y
  initX x _ := init_X _ x
  initB x _ := init_B _ x
  test x _ := zero_bit _ x
  test' x _ := inverse_bit _ x
  stepX x _ := by
    rw [tick_X]
    exact l.pull_clock _ _ updateX_step x
  stepB x _ := by
    rw [tick_B]
    exact l.pull_clock _ _ updateB_step x
  readUndo x _ y _ := l.read_undo x y
  readA x _ y _ := (l.read_support x y).1
  readQ x _ y _ := (l.read_support x y).2.1
  readD x _ y _ := (l.read_support x y).2.2
  readClock x _ y _ := l.read_clock x y

end Layout
end
end RankClock
