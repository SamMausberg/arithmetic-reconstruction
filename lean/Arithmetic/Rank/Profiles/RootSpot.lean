import Arithmetic.Rank.Profiles.RootRead

/-!
# Coordinate measurements from the common test space
-/
namespace RankGap.Decoder.Board
open Module Transfer Scheme
noncomputable section

variable {Γ I U J σ K V W T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]
  (B : Board Γ I U J σ) {v : Private I U J → Vertex K V W} (hv : Matches B.graph v)
  {d : ℕ} (O : Oriented (B.frame hv) d) (Z : T →ₗ[K] W)
  (hz : ∀ i, B.test i → ∀ x, (v i).L (Z x) = 0)

/-- The visible coordinate of a vector of the common test space. -/
def part (i : σ) := (O.axis (some (B.spot i))).L ∘ₗ Z

variable [Fintype I] [Fintype σ]

include hz in
theorem supported :
    (pack O.axis O.off).P ∘ₗ Z =
      ∑ i, (O.axis (some (B.spot i))).Q ∘ₗ B.part hv O Z i := by
  classical
  apply LinearMap.ext
  intro x
  change combine O.axis (collect O.axis (Z x)) = _
  rw [combine_apply, LinearMap.sum_apply]
  let f := fun i => (O.axis i).Q ((O.axis i).L (Z x))
  let s := fun i => some (B.spot i)
  have hin : Function.Injective s := fun _ _ e => B.spot_inj (Option.some.inj e)
  change ∑ a, f a = ∑ i, f (s i)
  rw [← Finset.sum_image hin.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  have ht : B.test (.inl (.anchor a)) := by
    cases a with
    | none => exact True.intro
    | some j =>
      rintro ⟨i,rfl⟩
      exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,rfl⟩)
  have h0 := hz _ ht x
  change (O.axis a).P (Z x) = 0
  rw [O.agree, Vertex.P, LinearMap.comp_apply]
  change (v (.inl (.anchor a))).Q ((v (.inl (.anchor a))).L (Z x)) = 0
  rw [h0,map_zero]

variable [FiniteDimensional K V] [FiniteDimensional K W]

include hz in
theorem nearSpots (hd : dimFits O) :
    Near Z (∑ i, (O.axis (some (B.spot i))).Q ∘ₗ B.part hv O Z i) d := by
  rw [← B.supported hv O Z hz]
  have hs : Near (1 : End K W) (pack O.axis O.off).P d := (spare_rank O hd).le
  exact hs.pre Z

include hz in
theorem rankSpots (hd : dimFits O) (hi : Function.Injective Z) :
    finrank K T ≤ (∑ i, rk (B.part hv O Z i)) + d := by
  rw [← rk_inj hi]
  apply (B.nearSpots hv O Z hz hd).rank.trans
  apply Nat.add_le_add_right
  exact (rk_sum _ _).trans (Finset.sum_le_sum fun i _ => rk_comp_right _ _)

include hz in
theorem erased (hd : dimFits O) {x : Vertex K V W} {S : Scheme I Γ} {col : Bool}
    (hl : S.Legal col (B.frame hv) x) (i : σ)
    (off : ∀ j, i ≠ j → S.tag (B.spot j) = .empty)
    (h0 : ∀ w, x.L (Z w) = 0) :
    rk (rowPart O x S.hub (B.spot i) ∘ₗ B.part hv O Z i) ≤ d := by
  have ht := ((B.nearSpots hv O Z hz hd).symm.post x.L).post (O.Q S.hub x)
  have hu : x.L ∘ₗ (∑ i, (O.axis (some (B.spot i))).Q ∘ₗ B.part hv O Z i)
      = O.P (B.spot i) x ∘ₗ B.part hv O Z i := by
    ext w
    rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Fintype.sum_eq_single i]
    · rfl
    · intro j hj
      have he := (hl.blank O (off j (Ne.symm hj))).1
      change O.P (B.spot j) x (B.part hv O Z j w) = 0
      rw [he,LinearMap.zero_apply]
  rw [show x.L ∘ₗ Z = 0 from LinearMap.ext h0, LinearMap.comp_zero, hu, Near, sub_zero] at ht
  exact ht

end
end RankGap.Decoder.Board
