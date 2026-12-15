import Arithmetic.Rank.Expansion.RankExpanderRelation

/-!
Turning the subspace estimate into a quantitative rank estimate for the
distance to the commutant. The endomorphism need not be normal, bounded
in operator norm by a prescribed constant, invertible or diagonalizable.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {U : ι → End ℂ V}

def asGraph (A : End ℂ V) : Submodule ℂ (Double V) := A.graph

lemma graph_boundary {T : End ℂ V} (ht : ∀ x, ‖T x‖ = ‖x‖) (A : End ℂ V) :
    distance (asGraph A) ((asGraph A).map (twice T)) = 2 * rk (A*T - T*A) := by
  let J : V →ₗ[ℂ] Double V := T.prod (T.comp A)
  let X := asGraph A
  let K := LinearMap.ker (A*T - T*A)
  have hi := unitary_injective ht
  have hj : Function.Injective J := fun _ _ h => hi (congrArg (fun z : Double V => z.fst) h)
  have hi' := unitary_injective (twice_unitary ht)
  have he : (X ⊓ X.map (twice T) : Submodule ℂ (Double V)) = K.map J := by
    ext v
    constructor
    · rintro ⟨hx,w,hw,rfl⟩
      change w.snd = A w.fst at hw
      change T w.snd = A (T w.fst) at hx
      refine ⟨w.fst,?_,?_⟩
      · change A (T w.fst) - T (A w.fst) = 0
        rw [← hw,hx,sub_self]
      · change (T w.fst,T (A w.fst)) = (T w.fst,T w.snd)
        rw [hw]
    · rintro ⟨x,hx,rfl⟩
      change A (T x) - T (A x) = 0 at hx
      exact ⟨(sub_eq_zero.mp hx).symm,WithLp.toLp 2 (x,A x),rfl,rfl⟩
  have hX : finrank ℂ X = finrank ℂ V := graph_dim A
  have hK : rk (A*T - T*A) + finrank ℂ K = finrank ℂ V :=
    (A*T - T*A).finrank_range_add_finrank_ker
  change distance X (X.map (twice T)) = _
  rw [distance,he,← (K.equivMapOfInjective J hj).finrank_eq,
    ← (X.equivMapOfInjective (twice T) hi').finrank_eq,hX]
  omega

theorem rank_commutant [Fintype ι] [Nonempty ι]
    (hu : ∀ a x, ‖U a x‖ = ‖x‖) {κ : ℝ} (hk : 0 < κ) (hg : Gap U κ) (A : End ℂ V) :
    ∃ B : End ℂ V, (∀ i, Commute B (U i)) ∧
      κ * Fintype.card ι * (rk (A - B) : ℝ) ≤ ∑ i, (rk (A * U i - U i * A) : ℝ) := by
  have hd : ∀ a x, ‖doubled U a x‖ = ‖x‖ := fun a => twice_unitary (hu a)
  obtain ⟨Y,hY,he⟩ := expansion hd hk (hg.double.projection hd hk) (asGraph A)
  obtain ⟨B,hB,hb⟩ := select_relation hY
  refine ⟨B,hB,?_⟩
  have hr : (rk (A - B) : ℝ) ≤ distance (asGraph A) Y := by
    exact_mod_cast relation_rank hb A
  have htot : totalBoundary (doubled U) (asGraph A) =
      2 * ∑ i, (rk (A * U i - U i * A) : ℝ) := by
    rw [totalBoundary,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [doubled,graph_boundary (hu i)]
    push_cast
    rfl
  rw [htot] at he
  linarith only [he,mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ κ * Fintype.card ι)]


end RankExpander
