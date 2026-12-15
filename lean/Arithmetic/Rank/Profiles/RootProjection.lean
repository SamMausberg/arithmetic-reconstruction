import Arithmetic.Rank.Profiles.RootJoin
import Arithmetic.Rank.Orientation.RigCorners

/-! The private anchors recover products up to the unused dimension. -/
namespace RankGap.Decoder
open Module Transfer
noncomputable section

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {F : SlotFit I K V W} {d : ℕ}

theorem agree_apart {x y z : Vertex K V W} (e : y.P = z.P) (h : z.apart x) : y.apart x := by
  constructor
  · intro v
    apply y.Q_inj
    change y.P (x.Q v) = y.Q 0
    rw [e]
    simp [Vertex.P, h.1 v]
  · intro v
    have hv : y.P (y.Q v) = y.Q v := congrArg _ (y.diag v)
    rw [← hv, e]
    exact h.2 _

theorem kill_coordinates (O : Oriented F d) {i : I} {x : Vertex K V W}
    (h : (F.anchor (some i)).apart x) : O.P i x = 0 ∧ O.Q i x = 0 := by
  have ha := agree_apart (O.agree (some i)) h
  exact ⟨LinearMap.ext ha.2, LinearMap.ext ha.1⟩

theorem dim_anchor [Fintype I] [FiniteDimensional K V] [FiniteDimensional K W]
    (F : SlotFit I K V W) :
    Fintype.card (Option I) * finrank K V ≤ finrank K W := by
  have h := rk_codomain (pack F.anchor F.off).Q
  rw [rk_inj (pack F.anchor F.off).Q_inj, Module.finrank_pi_fintype] at h
  simpa using h

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- The reverse product of approximate inverses is just as good. -/
theorem reverse_product {a b : End K V} (h : Near (a*b) 1 d) : Near (b*a) 1 d := by
  let f : LinearMap.ker (b*a-1) →ₗ[K] LinearMap.ker (a*b-1) :=
    { toFun := fun x ↦ ⟨a x.val, by
        have hx : b (a x.val) = x.val := sub_eq_zero.mp x.property
        change a (b (a x.val)) - a x.val = 0
        rw [hx, sub_self]⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp }
  let g : LinearMap.ker (a*b-1) →ₗ[K] LinearMap.ker (b*a-1) :=
    { toFun := fun x ↦ ⟨b x.val, by
        have hx : a (b x.val) = x.val := sub_eq_zero.mp x.property
        change b (a (b x.val)) - b x.val = 0
        rw [hx, sub_self]⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp }
  have hfg : Function.LeftInverse f g := fun x ↦ Subtype.ext (sub_eq_zero.mp x.property)
  have hg := LinearMap.finrank_le_finrank_of_injective hfg.injective
  have hk := rk_null (a*b-1)
  have hk' := rk_null (b*a-1)
  unfold Near at *
  omega

variable [Fintype I]

def dimFits (_O : Oriented F d) : Prop :=
  finrank K W = Fintype.card (Option I) * finrank K V + d

theorem spare_rank (O : Oriented F d) (h : dimFits O) :
    rk (1 - (pack O.axis O.off).P) = d := by
  have hr := rk_complement (pack O.axis O.off).P_id
  rw [rk_vertex, Module.finrank_pi_fintype] at hr
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hr
  unfold dimFits at h
  omega

theorem aggregate (O : Oriented F d) (h : dimFits O) (x y : Vertex K V W)
    (hx : (F.anchor none).apart x) :
    Near (∑ i, O.P i x * O.Q i y) (x.L ∘ₗ y.Q) d := by
  have hs : Near (pack O.axis O.off).P 1 d := by
    rw [Near, rk_symm]
    exact (spare_rank O h).le
  have ha : Near (x.L ∘ₗ (pack O.axis O.off).P ∘ₗ y.Q) (x.L ∘ₗ y.Q) d :=
    (hs.pre y.Q).post x.L
  have ha0 := (agree_apart (O.agree none) hx).2
  have he : x.L ∘ₗ (pack O.axis O.off).P ∘ₗ y.Q = ∑ i, O.P i x * O.Q i y := by
    apply LinearMap.ext
    intro v
    change x.L (combine O.axis (collect O.axis (y.Q v))) = (∑ i, O.P i x * O.Q i y) v
    rw [combine_apply, map_sum, Fintype.sum_option, ha0, zero_add, LinearMap.sum_apply]
    rfl
  rwa [he] at ha

variable (O : Oriented F d)

def rowPart (x : Vertex K V W) (hub i : I) : End K V := O.Q hub x * O.P i x

def colPart (x : Vertex K V W) (hub i : I) : End K V := O.Q i x * O.P hub x

theorem aggregate_parts (h : dimFits O) {x y : Vertex K V W}
    (hx : (F.anchor none).apart x) (hxy : x.forbids y) (i j : I) :
    Near (∑ k, rowPart O x i k * colPart O y j k) 0 d := by
  have hn := (((aggregate O h x y hx).left (O.Q i x)).right (O.P j y))
  rw [show x.L ∘ₗ y.Q = 0 from LinearMap.ext hxy, mul_zero, zero_mul,
    Finset.mul_sum, Finset.sum_mul] at hn
  simpa only [rowPart, colPart, mul_assoc] using hn

/-- If the unused components contribute at most e rank each, the basis
coordinate of the extra vertex is invertible up to a controlled error. -/
theorem hub_near (h : dimFits O) {x : Vertex K V W} (hx : (F.anchor none).apart x)
    (hub : I) {e : ℕ} (lo : ∀ i, i ≠ hub → rk (O.P i x * O.Q i x) ≤ e) :
    Near (O.Q hub x * O.P hub x) 1 (Fintype.card I * e + d) := by
  classical
  apply reverse_product
  have ha := aggregate O h x x hx
  rw [show x.L ∘ₗ x.Q = 1 from LinearMap.ext x.diag] at ha
  have hp : Near (O.P hub x * O.Q hub x) (∑ k, O.P k x * O.Q k x)
      (Fintype.card I * e) := by
    let f : I → End K V := fun i ↦ O.P i x * O.Q i x
    have ht := rk_sum (Finset.univ.erase hub) f
    have hb : ∑ i ∈ Finset.univ.erase hub, rk (f i) ≤ Fintype.card I * e := by
      have bound := Finset.sum_le_sum (s := Finset.univ.erase hub) (f := fun i ↦ rk (f i))
        (g := fun _ ↦ e) (fun i hi ↦ lo i (Finset.mem_erase.mp hi).1)
      rw [Finset.sum_const, smul_eq_mul] at bound
      exact bound.trans (Nat.mul_le_mul_right e (Finset.card_le_univ _))
    change rk (f hub - ∑ i, f i) ≤ _
    rw [rk_symm, ← Finset.sum_erase_eq_sub (Finset.mem_univ hub)]
    exact ht.trans hb
  exact hp.trans ha

end
end RankGap.Decoder
