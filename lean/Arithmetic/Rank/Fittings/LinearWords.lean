import Arithmetic.Rank.Fittings.Words
import Arithmetic.Rank.Fittings.UpperModel

/-!
Linearize the permutations on Bool × Fin N. The two copies of K^N are the
ordered subaxes of one full axis. A transposition always has the form
I minus an outer product, even in characteristic two.
-/

namespace RankGap.Graph922.Cycle

open RankGap Letter

noncomputable section

abbrev DSpace (K : Type*) (N : ℕ) := (Fin N → K) × (Fin N → K)

variable (K : Type*) [Field K] {N : ℕ}

def flatten (N : ℕ) : DSpace K N ≃ₗ[K] (I N → K) where
  toFun x i := if i.1 then x.2 i.2 else x.1 i.2
  invFun x := (fun i => x (false,i), fun i => x (true,i))
  left_inv := by intro x; rfl
  right_inv := by intro x; funext i; rcases i with ⟨b,i⟩; cases b <;> rfl
  map_add' := by intro x y; funext i; rcases i with ⟨b,i⟩; cases b <;> rfl
  map_smul' := by intro c x; funext i; rcases i with ⟨b,i⟩; cases b <;> rfl

def act (p : Equiv.Perm (I N)) : DSpace K N ≃ₗ[K] DSpace K N :=
  (flatten K N).trans ((LinearEquiv.funCongrLeft K K p.symm).trans (flatten K N).symm)

theorem act_eval (p : Equiv.Perm (I N)) (x : DSpace K N) (i : I N) :
    flatten K N (act K p x) i = flatten K N x (p.symm i) := by
  simp only [act, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem act_mul (p q : Equiv.Perm (I N)) (x : DSpace K N) :
    act K (p*q) x = act K p (act K q x) := by
  apply (flatten K N).injective
  funext i
  rw [act_eval, act_eval, act_eval]
  rfl

theorem act_one (N : ℕ) :
    act K (1 : Equiv.Perm (I N)) = LinearEquiv.refl K _ := by
  apply LinearEquiv.ext
  intro x
  apply (flatten K N).injective
  funext i
  rw [act_eval]
  rfl

theorem act_flip (N : ℕ) :
    act K (word N R) = LinearEquiv.prodComm K (Fin N → K) (Fin N → K) := by
  apply LinearEquiv.ext
  intro x
  apply (flatten K N).injective
  funext i
  have inv : (word N R).symm i = flip i := by
    apply (word N R).injective
    rw [Equiv.apply_symm_apply]
    exact (flip_involutive i).symm
  rw [act_eval, inv]
  rcases i with ⟨b,i⟩
  cases b <;> rfl

def diff (i j : I N) : DSpace K N →ₗ[K] K :=
  ((LinearMap.proj i : (I N → K) →ₗ[K] K) - (LinearMap.proj j : (I N → K) →ₗ[K] K)) ∘ₗ (flatten K N).toLinearMap

def put (i j : I N) : K →ₗ[K] DSpace K N :=
  (flatten K N).symm.toLinearMap ∘ₗ
    (LinearMap.single K (fun _ => K) i - LinearMap.single K (fun _ => K) j)

theorem diff_same (i : I N) (x : DSpace K N) : diff K i i x = 0 := by simp [diff]
theorem put_same (i : I N) (v : K) : put K i i v = 0 := by simp [put]

theorem swap_act (i j : I N) (x : DSpace K N) :
    act K (Equiv.swap i j) x = x - put K i j (diff K i j x) := by
  apply (flatten K N).injective
  funext k
  have inv : (Equiv.swap i j).symm k = Equiv.swap i j k := by
    apply (Equiv.swap i j).injective
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_self]
  rw [act_eval, inv]
  simp only [put, diff, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub,
    LinearEquiv.apply_symm_apply, LinearMap.sub_apply, LinearMap.single_apply,
    LinearMap.proj_apply, Pi.sub_apply, Pi.single_apply, Equiv.swap_apply_def]
  by_cases a : k = i
  · subst k
    by_cases b : i = j
    · subst j
      simp
    · simp [b]
  by_cases b : k = j
  · subst k
    simp [a]
  · simp [a,b]

end
end RankGap.Graph922.Cycle
