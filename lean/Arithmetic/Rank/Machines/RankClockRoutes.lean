import Arithmetic.Rank.Machines.RankClockIndices
import Arithmetic.Rank.Machines.RankClockSpaces

/-!
Extension by zero along an embedding, and the two partial inverses supplied
by a matching of the finite labels. None of these lemmas uses characteristic.
-/
namespace RankClock
open LinearMap Module
noncomputable section
variable {K I J Z : Type*} [Field K]

def route (a : Z ↪ I) (b : Z ↪ J) : (I → K) →ₗ[K] (J → K) where
  toFun x := Function.extend b (x ∘ a) 0
  map_add' x y := by
    ext j
    rw [Pi.add_apply]
    by_cases h : ∃ z, b z = j
    · obtain ⟨z,rfl⟩ := h
      rw [b.injective.extend_apply,b.injective.extend_apply,b.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h]
      simp
  map_smul' c x := by
    ext j
    rw [RingHom.id_apply,Pi.smul_apply]
    by_cases h : ∃ z, b z = j
    · obtain ⟨z,rfl⟩ := h
      rw [b.injective.extend_apply,b.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
      simp

@[simp] theorem route_hit (a : Z ↪ I) (b : Z ↪ J) (x : I → K) (z : Z) :
    route a b x (b z) = x (a z) :=
  b.injective.extend_apply _ _ _

theorem route_miss (a : Z ↪ I) (b : Z ↪ J) (x : I → K) (j : J) (h : ¬∃ z, b z = j) :
    route a b x j = 0 := Function.extend_apply' _ _ _ h

def diag (a : I → K) : End K (I → K) where
  toFun x i := a i * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by funext i; exact mul_left_comm _ _ _

@[simp] theorem diag_apply (a x : I → K) (i : I) : diag a x i = a i * x i := rfl

theorem route_diag (a : Z ↪ I) (b : Z ↪ J) (f : I → K) (g : J → K)
    (h : ∀ z, f (a z) = g (b z)) (x : I → K) :
    diag g (route a b x) = route a b (diag f x) := by
  funext j
  by_cases hj : ∃ z, b z = j
  · obtain ⟨z,rfl⟩ := hj
    simp [h]
  · rw [diag_apply,route_miss _ _ _ _ hj,route_miss _ _ _ _ hj,mul_zero]

def joinPair : ((I → K) × (I → K)) →ₗ[K] (I ⊕ I → K) where
  toFun x := Sum.elim x.1 x.2
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' c x := by funext i; cases i <;> rfl

def splitPair : (I ⊕ I → K) →ₗ[K] ((I → K) × (I → K)) where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem join_left (x y : I → K) (i : I) :
    joinPair (x,y) (.inl i) = x i := rfl
@[simp] theorem join_right (x y : I → K) (i : I) :
    joinPair (x,y) (.inr i) = y i := rfl

@[simp] theorem split_join (x : (I → K) × (I → K)) :
    splitPair (joinPair x) = x := rfl

@[simp] theorem join_split (x : I ⊕ I → K) :
    joinPair (splitPair x) = x := by funext i; cases i <;> rfl

theorem join_injective :
    Function.Injective (joinPair : ((I → K) × (I → K)) →ₗ[K] (I ⊕ I → K)) :=
  Function.LeftInverse.injective (f := joinPair) (g := splitPair) split_join

theorem join_diag (f g x y : I → K) :
    joinPair (diag f x,diag g y) =
      diag (Sum.elim f g) (joinPair (x,y)) := by funext i; cases i <;> rfl

theorem split_diag (f g : I → K) (x : I ⊕ I → K) :
    splitPair (diag (Sum.elim f g) x) =
      (diag f (splitPair x).1,diag g (splitPair x).2) := rfl

def mask (p : I → Option ℕ) (i : I) : K := if (p i).isSome then 1 else 0

theorem mask_twice (p : I → Option ℕ) :
    mask (K := K) (twice p) = Sum.elim (mask p) (mask p) := by
  funext i
  cases i <;> rfl

namespace Match
variable {p : I → Option ℕ} {q : J → Option ℕ} (m : Match p q)

def push : (I → K) →ₗ[K] (J → K) := route (source p) m.dst
def pull : (J → K) →ₗ[K] (I → K) := route m.dst (source p)

theorem back (x : I → K) : m.pull (m.push x) = diag (mask p) x := by
  funext i
  cases h : p i with
  | none =>
    rw [pull,route_miss _ _ _ _ (source_none h),diag_apply]
    simp [mask,h]
  | some j =>
    let z : Index p := ⟨j,i,h⟩
    change m.pull (m.push x) (source p z) = _
    rw [pull,push,route_hit,route_hit,diag_apply]
    have : source p z = i := rfl
    simp [mask,h,this]

theorem push_diag (f : I → K) (g : J → K)
    (h : ∀ z, f (source p z) = g (m.dst z)) (x : I → K) :
    diag g (m.push x) = m.push (diag f x) := route_diag _ _ _ _ h _

theorem pull_diag (f : I → K) (g : J → K)
    (h : ∀ z, f (source p z) = g (m.dst z)) (x : J → K) :
    diag f (m.pull x) = m.pull (diag g x) := route_diag _ _ _ _ (fun z => (h z).symm) _

theorem support (g : J → K) (h : ∀ z, g (m.dst z) = 1) (x : I → K) :
    diag g (m.push x) = m.push x := by
  rw [m.push_diag (fun _ => 1) g (fun z => (h z).symm)]
  have he : diag (fun _ => (1:K)) x = x := by simp [funext_iff]
  rw [he]

end Match

theorem same_slots {p : I → Option ℕ} {q : J → Option ℕ}
    (m : Match (twice p) q) (x y : I → K) :
    splitPair (m.pull (m.push (joinPair (x,y)))) = (diag (mask p) x,diag (mask p) y) := by
  rw [m.back,mask_twice,split_diag,split_join]

end
end RankClock
