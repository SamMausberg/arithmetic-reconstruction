import Arithmetic.Rank.Machines.RankUniversalCodes
import Arithmetic.Rank.Machines.RankUniversalSystem
import Arithmetic.Rank.Machines.RankClockCodes

/-!
Two coordinate labelings of one finite vector space give exact clock
and reader maps. All equations hold everywhere, including the last
time label, where the forward partial inverse may vanish.
-/
namespace RankUniversal.Layout
open LinearMap Module
open RankClock (diag mask earlier starting Index source source_label earlier_iff
  splitPair joinPair join_diag split_diag join_split same_slots mask_diff)
open Tag (bit scale)
noncomputable section

variable {ι I K : Type*} [Field K] {p : Machine ι} {k : ℕ}
  (l : Layout p k I) (t : Tag K k)

theorem dup_val {Y : Type*} (a : I → Option ℕ) (f : Option ℕ → Y) (i : I ⊕ I) :
    Sum.elim (f ∘ a) (f ∘ a) i = f (RankClock.twice a i) := by cases i <;> rfl

omit [Field K] in
theorem clock_route (f g : Option ℕ → K)
    (h : ∀ j, j+1 ≤ k → f (some (j+1)) = g (some j))
    (z : Index (RankClock.twice (earlier ∘ l.a))) :
    Sum.elim (f ∘ l.a) (f ∘ l.a) (source _ z) = (g ∘ l.a) (l.clock.dst z) := by
  have hs : earlier (RankClock.twice l.a (source _ z)) = some z.1 :=
    (dup_val _ earlier _).symm.trans (source_label z)
  rw [dup_val, (earlier_iff _ _).mp hs, Function.comp_apply,l.clock.label]
  exact h _ (l.bounded _ _ (l.clock.label z))

theorem pull_clock (f g : Option ℕ → K)
    (h : ∀ j, j+1 ≤ k → f (some (j+1)) = g (some j)) (x : I → K) :
    twice (diag (f ∘ l.a)) (splitPair (l.clock.pull x)) =
      splitPair (l.clock.pull (diag (g ∘ l.a) x)) := by
  rw [← l.clock.pull_diag _ _ (l.clock_route f g h)]
  rfl

theorem push_clock (f g : Option ℕ → K)
    (h : ∀ j, j+1 ≤ k → f (some (j+1)) = g (some j)) (x y : I → K) :
    diag (g ∘ l.a) (l.clock.push (joinPair (x,y))) =
      l.clock.push (joinPair (diag (f ∘ l.a) x,diag (f ∘ l.a) y)) := by
  rw [join_diag,l.clock.push_diag _ _ (l.clock_route f g h)]

theorem active_clock (x y : I → K) :
    diag (mask l.a) (l.clock.push (joinPair (x,y))) = l.clock.push (joinPair (x,y)) := by
  apply l.clock.support
  intro z
  simp [mask,l.clock.label z]

theorem time_clock (x y : I → K) :
    diag (t.time ∘ l.a) (l.clock.push (joinPair (x,y))) =
      l.clock.push (joinPair (t.z⁻¹ • diag (t.time ∘ l.a) x,
        t.z⁻¹ • diag (t.time ∘ l.a) y)) := by
  let f := fun v => t.z⁻¹ * t.time v
  have he (x : I → K) : t.z⁻¹ • diag (t.time ∘ l.a) x = diag (f ∘ l.a) x := by
    funext i
    simp [f,mul_assoc]
  rw [he,he,l.push_clock f t.time (fun j _ => t.back_time j)]

theorem weight_clock (x y : I → K) :
    l.clock.push (joinPair (x,y)) =
      diag (t.code ∘ l.a) (l.clock.push (joinPair (
        diag (fun i => (t.code (l.a i))⁻¹) (diag (t.time ∘ l.a) x - x),
        diag (fun i => (t.code (l.a i))⁻¹) (diag (t.time ∘ l.a) y - y)))) := by
  let f := fun v => (t.code v)⁻¹ * (t.time v - 1)
  let g := fun v => (t.code v)⁻¹
  have he (x : I → K) : diag (fun i => (t.code (l.a i))⁻¹) (diag (t.time ∘ l.a) x - x) =
      diag (f ∘ l.a) x := by
    funext i
    simp [f,mul_assoc,sub_one_mul]
  rw [he,he,← l.push_clock f g t.back_weight]
  exact ((l.code_cancel t _).trans (l.active_clock x y)).symm

def readMap : End K ((I → K) × (I → K)) :=
  splitPair.comp (l.read.push.comp joinPair)

def readBack : End K ((I → K) × (I → K)) :=
  splitPair.comp (l.read.pull.comp joinPair)

theorem read_undo (x y : I → K) : l.readBack (l.readMap (x,y)) =
    (diag (mask l.b) x,diag (mask l.b) y) := by
  simp only [readBack,readMap,comp_apply,join_split]
  exact same_slots _ _ _

theorem read_support (u v : I → K)
    (ha : ∀ i j, l.a i = some j → p.emit j = 1 → u i = 1)
    (hb : ∀ i j, l.b i = some (j+1) → v i = 1) (x y : I → K) :
    (diag u (l.readMap (x,y)).1,diag v (l.readMap (x,y)).2) = l.readMap (x,y) := by
  have hs (z : Index (RankClock.twice l.b)) : Sum.elim u v (l.read.dst z) = 1 := by
    have hz := l.read.label z
    cases h : l.read.dst z with
    | inl i =>
      rw [h] at hz
      obtain ⟨hi,he⟩ := (p.emitting_iff (l.a i) z.1).mp hz
      exact ha i _ hi he
    | inr i =>
      rw [h] at hz
      exact hb i _ ((earlier_iff (l.b i) z.1).mp hz)
  have h := l.read.support (Sum.elim u v) hs (joinPair (x,y))
  exact congrArg splitPair h

theorem read_diag (f g h : Option ℕ → K)
    (ha : ∀ j, g (some j) = f (some j))
    (hb : ∀ j, h (some (j+1)) = f (some j)) (x y : I → K) :
    (diag (g ∘ l.a) (l.readMap (x,y)).1,diag (h ∘ l.b) (l.readMap (x,y)).2) =
      l.readMap (diag (f ∘ l.b) x,diag (f ∘ l.b) y) := by
  have he (z : Index (RankClock.twice l.b)) :
      Sum.elim (f ∘ l.b) (f ∘ l.b) (source _ z) =
      Sum.elim (g ∘ l.a) (h ∘ l.b) (l.read.dst z) := by
    rw [dup_val,source_label z]
    have hz := l.read.label z
    cases ht : l.read.dst z with
    | inl i =>
      rw [ht] at hz
      obtain ⟨hi,_⟩ := (p.emitting_iff (l.a i) z.1).mp hz
      simp [hi,ha]
    | inr i =>
      rw [ht] at hz
      have hi := (earlier_iff (l.b i) z.1).mp hz
      simp [hi,hb]
  simp only [readMap,comp_apply,join_diag,← l.read.push_diag _ _ he,split_diag]

theorem read_active (x y : I → K) :
    diag (mask l.a) (l.readMap (x,y)).1 = (l.readMap (x,y)).1 ∧
    diag (mask l.b) (l.readMap (x,y)).2 = (l.readMap (x,y)).2 := by
  have h := l.read_support (mask l.a) (mask l.b)
    (fun i j hi _ => by simp [mask,hi]) (fun i j hi => by simp [mask,hi]) x y
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem read_bit (c : ι) (hc : ∀ j, p.emit j = 1 → p.run j c = 0) (x y : I → K) :
    diag (bit p c ∘ l.a) (l.readMap (x,y)).1 = (l.readMap (x,y)).1 := by
  have h := l.read_support (bit p c ∘ l.a) (mask l.b)
    (fun i j hi he => by simp [bit,hi,hc _ he]) (fun i j hi => by simp [mask,hi]) x y
  exact congrArg Prod.fst h

theorem read_clock (x y : I → K) :
    (diag (t.time ∘ l.a) (l.readMap (x,y)).1,diag (t.time ∘ l.b) (l.readMap (x,y)).2) =
      ((l.readMap (diag (t.time ∘ l.b) x,diag (t.time ∘ l.b) y)).1,
        t.z • (l.readMap (diag (t.time ∘ l.b) x,diag (t.time ∘ l.b) y)).2) := by
  have h := l.read_diag t.time t.time (fun j => t.z⁻¹ * t.time j) (fun _ => rfl)
    t.back_time x y
  rw [← h]
  congr 1
  funext i
  simp [mul_assoc,mul_inv_cancel_left₀ t.nz]

theorem read_weight (x y : I → K) :
    (diag (t.code ∘ l.a) (l.readMap (x,y)).1,diag (t.code ∘ l.b) (l.readMap (x,y)).2) =
      ((l.readMap (diag (t.code ∘ l.b) x,diag (t.code ∘ l.b) y)).1,
        (l.readMap (diag (t.code ∘ l.b) (t.z • diag (t.time ∘ l.b) x-x),
          diag (t.code ∘ l.b) (t.z • diag (t.time ∘ l.b) y-y))).2) := by
  let f := fun v => t.code v * (t.z * t.time v - 1)
  have he (x : I → K) : diag (t.code ∘ l.b) (t.z • diag (t.time ∘ l.b) x-x) =
      diag (f ∘ l.b) x := by
    funext i
    simp [f,sub_one_mul,mul_assoc]
  rw [he,he]
  have h₁ := l.read_diag t.code t.code (t.code ∘ earlier) (fun _ => rfl) (fun _ => rfl) x y
  have h₂ := l.read_diag f f t.code (fun _ => rfl) (fun j => (t.forward_weight j).symm) x y
  rw [← h₁,← h₂]

end
end RankUniversal.Layout
