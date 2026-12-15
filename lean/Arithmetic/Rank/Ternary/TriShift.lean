import Arithmetic.Rank.Ternary.TriRank
import Arithmetic.Rank.Fittings.Obstruction

/-!
# A characteristic-free finite-dimensional inconsistency with rank-one errors

A is the truncated shift on functions. C keeps the even coordinates.
T lists the even indices before the odd indices, with one boundary
discrepancy in TA = A²T. The commutator CA-AC is a signed shift and
has a right inverse off a single coordinate, in every characteristic.
-/
namespace RankGap.Ternary.Shift

open Module Transfer

noncomputable section

abbrev Vec (K : Type*) (N : ℕ) := Fin N → K

variable (K : Type*) [Field K] (N : ℕ)

def A : End K (Vec K N) := LinearMap.pi fun i =>
  if h : i.val+1 < N then LinearMap.proj ⟨i.val+1,h⟩ else 0

def C : End K (Vec K N) := LinearMap.pi fun i =>
  if i.val % 2 = 0 then LinearMap.proj i else 0

def B : End K (Vec K N) := LinearMap.pi fun i =>
  if i.val % 2 = 1 then LinearMap.proj ⟨i.val-1,by omega⟩
  else -LinearMap.proj ⟨i.val-1,by omega⟩

theorem A_apply (x : Vec K N) (i : Fin N) :
    A K N x i = if h : i.val+1 < N then x ⟨i.val+1,h⟩ else 0 := by
  simp only [A,LinearMap.pi_apply]
  split <;> rfl

theorem C_apply (x : Vec K N) (i : Fin N) :
    C K N x i = if i.val % 2 = 0 then x i else 0 := by
  simp only [C,LinearMap.pi_apply]
  split <;> rfl

theorem B_apply (x : Vec K N) (i : Fin N) :
    B K N x i = if i.val % 2 = 1 then x ⟨i.val-1,by omega⟩
      else -x ⟨i.val-1,by omega⟩ := by
  simp only [B,LinearMap.pi_apply]
  split <;> rfl

theorem A2_apply (x : Vec K N) (i : Fin N) :
    (A K N * A K N) x i = if h : i.val+2 < N then x ⟨i.val+2,h⟩ else 0 := by
  rw [End.mul_apply,A_apply]
  by_cases t : i.val+1 < N
  · rw [dif_pos t,A_apply]
  · rw [dif_neg t,dif_neg (by omega)]

theorem C_sq : C K N * (A K N * A K N) = A K N * A K N * C K N := by
  apply LinearMap.ext
  intro x
  funext i
  change C K N ((A K N * A K N) x) i = (A K N * A K N) (C K N x) i
  rw [C_apply,A2_apply,A2_apply]
  by_cases t : i.val+2 < N
  · rw [dif_pos t,dif_pos t,C_apply]
    simp only [show (i.val+2)%2 = i.val%2 by omega]
  · simp [t]

def shuffle (i : Fin N) : Fin N :=
  ⟨if i.val % 2 = 0 then i.val/2 else (N+1)/2 + i.val/2,by split <;> omega⟩

theorem shuffle_inj : Function.Injective (shuffle N) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [shuffle] at e
  split_ifs at e <;> apply Fin.ext <;> omega

def T : End K (Vec K N) := LinearMap.pi fun i => LinearMap.proj (shuffle N i)

theorem T_apply (x : Vec K N) (i : Fin N) : T K N x i = x (shuffle N i) := rfl

theorem T_inj : Function.Injective (T K N) := by
  intro x y h
  funext i
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective (shuffle_inj N) i
  exact congrFun h j

def S : End K (Vec K N) :=
  (LinearEquiv.ofBijective (T K N)
    ⟨T_inj K N,LinearMap.surjective_of_injective (T_inj K N)⟩).symm.toLinearMap

theorem ST : S K N * T K N = 1 := by
  let e := LinearEquiv.ofBijective (T K N)
    ⟨T_inj K N,LinearMap.surjective_of_injective (T_inj K N)⟩
  apply LinearMap.ext
  exact e.symm_apply_apply

theorem TS : T K N * S K N = 1 := LinearMap.mul_eq_one_comm.mp (ST K N)

theorem row_error {f g : End K (Vec K N)} (a : Fin N)
    (h : ∀ i : Fin N, i ≠ a → ∀ x, f x i = g x i) : Near f g 1 := by
  let L := LinearMap.single K (fun _ : Fin N => K) a
  let R := (LinearMap.proj a : Vec K N →ₗ[K] K) ∘ₗ (f-g)
  have eq : f-g = L ∘ₗ R := by
    apply LinearMap.ext
    intro x
    funext i
    by_cases e : i = a
    · subst i
      simp [L,R]
    · simp [L,R,e,h i e]
  rw [Near,eq]
  exact (rk_comp_right _ _).trans ((rk_codomain _).trans_eq (finrank_self K))

theorem TA (hN : 0 < N) :
    Near (T K N * A K N) (A K N * A K N * T K N) 1 := by
  let a : Fin N := ⟨2*((N-1)/2),by omega⟩
  apply row_error K N a
  intro i ne x
  have hne : i.val ≠ 2*((N-1)/2) := fun e => ne (Fin.ext e)
  rw [End.mul_apply,End.mul_apply,T_apply,A_apply,A2_apply]
  by_cases h : i.val+2 < N
  · have step : (shuffle N i).val+1 = (shuffle N ⟨i.val+2,h⟩).val := by
      simp only [shuffle]
      split_ifs <;> omega
    have t : (shuffle N i).val+1 < N := step ▸ (shuffle N ⟨i.val+2,h⟩).isLt
    rw [dif_pos t,dif_pos h,T_apply]
    exact congrArg x (Fin.ext step)
  · have t : ¬ (shuffle N i).val+1 < N := by
      simp only [shuffle]
      split <;> omega
    rw [dif_neg t,dif_neg h]

theorem commutator (hN : 0 < N) :
    Near ((C K N * A K N - A K N * C K N) * B K N) 1 1 := by
  let a : Fin N := ⟨N-1,by omega⟩
  apply row_error K N a
  intro i ne x
  have hi : i.val ≠ N-1 := fun e => ne (Fin.ext e)
  have t : i.val+1 < N := by omega
  rw [End.mul_apply,LinearMap.sub_apply,Pi.sub_apply,End.mul_apply,End.mul_apply,
    C_apply,A_apply,A_apply,dif_pos t,dif_pos t,C_apply,B_apply,End.one_apply]
  by_cases e : i.val%2 = 0
  · simp [e,show (i.val+1)%2=1 by omega]
  · simp [e,show (i.val+1)%2=0 by omega]

end
end RankGap.Ternary.Shift
