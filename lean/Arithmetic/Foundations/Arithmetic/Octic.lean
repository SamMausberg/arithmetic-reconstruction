import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic

namespace Octic

/- An element of a kernel whose conjugates generate the kernel makes a lift proper. -/
theorem proper {Γ E G : Type*} [Group Γ] [Group E] [Group G]
    (p : E →* G) (f : Γ →* E) (hits : Function.Surjective fun x => p (f x))
    (comm : ∀ a b, p a = 1 → p b = 1 → a * b = b * a)
    (s : Γ) (hs : p (f s) = 1)
    (gen : ∀ a, p a = 1 → ∃ L : List E, a = (L.map fun t => t * f s * t⁻¹).prod) :
    Function.Surjective f := by
  have conj (t : E) : ∃ x, f x = t * f s * t⁻¹ := by
    obtain ⟨x,hx⟩ := hits (p t)
    change p (f x) = p t at hx
    have ht : p ((f x)⁻¹ * t) = 1 := by rw [map_mul,map_inv,hx,inv_mul_cancel]
    have he : t * f s = f x * f s * ((f x)⁻¹ * t) := by
      rw [mul_assoc (f x) (f s), ← comm _ _ ht hs, ← mul_assoc, mul_inv_cancel_left]
    refine ⟨x*s*x⁻¹, ?_⟩
    rw [map_mul,map_mul,map_inv,he,mul_assoc (f x * f s),mul_inv_cancel_right]
  have allL (L : List E) : ∃ x, f x = (L.map fun t => t * f s * t⁻¹).prod := by
    induction L with
    | nil => exact ⟨1, by simp⟩
    | cons a l ih =>
      obtain ⟨x,hx⟩ := conj a
      obtain ⟨y,hy⟩ := ih
      exact ⟨x*y, by simp [map_mul,hx,hy]⟩
  intro t
  obtain ⟨x,hx⟩ := hits (p t)
  change p (f x) = p t at hx
  obtain ⟨L,hL⟩ := gen (t * (f x)⁻¹) (by rw [map_mul,map_inv,hx,mul_inv_cancel])
  obtain ⟨y,hy⟩ := allL L
  exact ⟨y*x, by rw [map_mul,hy,← hL,inv_mul_cancel_right]⟩

/- The restriction to the zero block has sign κ(g) at alternate positions.
   Evaluate the factor at zero, writing c for the second translation. -/
def b (d t : Nat) := (t/d)%2
def k (row : Nat) (t u : Nat) :=
  match row with
  | 0 => if u == 3 || u == 5 then 1 else 0
  | 1 => if u == 5 || u == 7 then 1 else 0
  | 2 => if u == 3 || u == 7 then 1 else 0
  | _ => b 4 t

def mask (row t u : Nat) : Nat :=
  match row with
  | 0 | 1 => 85 * k row t u
  | 2 => 51 * k row t u
  | _ => (if u == 7 then 14 else if u == 5 then 10 else if u == 3 then 4 else 0)
           ^^^ (15 * b 4 t)

def equation (row d t u c v : Nat) : Bool :=
  let y := (u * (8-t)) % 8
  let m := mask row t u
  let n := mask row c v
  let r := mask row ((t+u*c)%8) ((u*v)%8)
  ((m + (n >>> y) + r) % 2 == b d t * k row c v) &&
    (k row ((t+u*c)%8) ((u*v)%8) == (k row t u + k row c v)%2)

def checkRow (row d : Nat) : Bool :=
  let us := [1,3,5,7]
  let bs := (List.range (8/d)).map (fun i => d*i)
  bs.all (fun t => us.all (fun u => bs.all (fun c => us.all (fun v =>
    equation row d t u c v))))

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem factors :
    checkRow 0 1 = true ∧ checkRow 1 1 = true ∧
    checkRow 2 2 = true ∧ checkRow 3 4 = true := by
  decide +kernel

end Octic
