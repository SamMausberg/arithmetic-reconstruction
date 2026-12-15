import Arithmetic.Rank.Profiles.GraphProfiles

/-! 
# The lower threshold for nonattainment

On a complementary edge two projections are within the excess dimension of
being each other's complement. Along an odd closed walk this compares
a projection with its complement. Their difference is an involution even
in characteristic two.
-/
namespace RankGap.Profiles
open Module Graph922 Transfer SimpleGraph
noncomputable section

variable {α K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]
  {G : SimpleGraph α} {v : α → Vertex K V W}

theorem on_edge {a b : Vertex K V W} (h : a.apart b) :
    2*finrank K V ≤ finrank K W ∧
      Near a.P (1-b.P) (finrank K W - 2*finrank K V) := by
  have h₁ := Vertex.P_zero h.1
  have h₂ := Vertex.P_zero h.2
  have hi : (a.P+b.P)*(a.P+b.P) = a.P+b.P := by
    rw [add_mul,mul_add,mul_add,h₁,h₂,a.P_id,b.P_id,add_zero,zero_add]
  have hh := rk_complement hi
  rw [rk_orth_add a.P_id b.P_id h₁ h₂,rk_vertex,rk_vertex,← two_mul] at hh
  refine ⟨by omega,?_⟩
  rw [Near,rk_symm,show 1-b.P-a.P = 1-(a.P+b.P) by abel]
  omega

theorem on_walk (h : Matches G v) {i j : α} (w : Gᶜ.Walk i j) :
    Near (v i).P (if Even w.length then (v j).P else 1-(v j).P)
      (w.length * (finrank K W - 2*finrank K V)) := by
  induction w with
  | nil =>
    simp only [Walk.length_nil,Even.zero, if_true,zero_mul]
    exact Near.refl _
  | @cons i k j a w ih =>
    have ne : (v i).apart (v k) :=
      ⟨h _ _ a.1 a.2, h _ _ a.symm.1 a.symm.2⟩
    have ht := (on_edge ne).2.trans ((Near.refl (1 : End K W)).sub ih)
    rw [Nat.zero_add, Nat.add_comm] at ht
    rw [Walk.length_cons, Nat.succ_mul]
    convert ht using 1
    simp only [Nat.even_iff]
    split_ifs <;> first | rfl | exact sub_sub_cancel _ _ | symm; exact sub_sub_cancel _ _ | omega

omit [FiniteDimensional K W] in
theorem reflection_rank (a : Vertex K V W) :
    rk (a.P - (1-a.P)) = finrank K W := by
  let T := a.P - (1-a.P)
  have he : T*T = 1 := by
    have h₁ : a.P * T = a.P := by
      simp only [T, mul_sub, a.P_id,mul_one,sub_self,sub_zero]
    have h₂ : (1-a.P) * T = -(1-a.P) := by
      rw [sub_mul,h₁,one_mul]
      unfold T
      abel
    calc
      T*T = a.P*T - (1-a.P)*T := sub_mul _ _ _
      _ = 1 := by rw [h₁,h₂,sub_neg_eq_add,add_sub_cancel]
  exact rk_inj (show Function.Injective T from fun x y h => by
    have hh : (T*T) x = (T*T) y := congrArg T h
    rwa [he] at hh)

theorem on_odd (h : Matches G v) {i : α} (w : Gᶜ.Walk i i) (ho : ¬Even w.length) :
    finrank K W ≤ w.length * (finrank K W - 2*finrank K V) := by
  have hh := on_walk h w
  rwa [if_neg ho, Near, reflection_rank] at hh

end
end RankGap.Profiles
