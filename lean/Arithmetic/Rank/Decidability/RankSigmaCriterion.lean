import Arithmetic.Rank.Decidability.RankSigmaThree

/-!
A general upper bound for countable families of zero sets with an
effective test on rationals and no assumed modulus of continuity.
-/
namespace RankUniversal.Postfix
open Primrec Denumerable
noncomputable section

structure RootTest (A : Type*) [Primcodable A] (P : ℝ → Prop) where
  fn : A → ℝ → ℝ
  ok : A → Prop
  correct : ∀ x, P x ↔ ∃ i, ok i ∧ fn i x = 0
  cont : ∀ i, Continuous (fn i)
  valid : PrimrecPred ok
  small : PrimrecPred (fun z : A × ℕ × Witness =>
    0 < z.2.2.1 ∧ |fn z.1 (ratio z.2.2)| < 1/(z.2.1+1:ℝ))

namespace RootTest
variable {A : Type*} [Denumerable A] {P : ℝ → Prop} (r : RootTest A P)

def condition (p : ℕ) (s : Instance) (i : A) (q : ℕ × Witness) (v : Witness) :=
  r.ok i ∧ (¬ Valid p s q.2 ∨ (test p s v q.2 ∧
    (0 < v.1 ∧ |r.fn i (ratio v)| < 1/(q.1+1:ℝ))))

theorem primitive (p : ℕ) :
    PrimrecPred (fun z : ((ℕ × A) × ℕ × Witness) × Witness =>
      r.condition p (ofNat Instance z.1.1.1) z.1.1.2 z.1.2 z.2) := by
  have hs : Primrec (fun z : ((ℕ × A) × ℕ × Witness) × Witness =>
      ofNat Instance z.1.1.1) := (Primrec.ofNat Instance).comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun z : ((ℕ × A) × ℕ × Witness) × Witness => z.1.1.2) :=
    snd.comp (fst.comp fst)
  have hu : Primrec (fun z : ((ℕ × A) × ℕ × Witness) × Witness => z.1.2.2) :=
    snd.comp (snd.comp fst)
  exact (r.valid.comp hi).and ((valid_prim p hs hu).not.or
    ((test_prim p hs snd hu).and
      (r.small.comp (hi.pair ((fst.comp (snd.comp fst)).pair snd)))))

theorem iff_at {p : ℕ} {s : Instance} {x : ℝ} (hx : IsGLB (certificates p s) x) :
    P x ↔ ∃ i, ∀ q, ∃ v, r.condition p s i q v := by
  rw [r.correct]
  apply exists_congr
  intro i
  rw [root_at_glb hx (r.cont i)]
  constructor
  · rintro ⟨hi,h⟩ ⟨k,u⟩
    by_cases hu : Valid p s u
    · obtain ⟨_,⟨v,hv,rfl⟩,hle,hsmall⟩ := h k _ ⟨u,hu,rfl⟩
      exact ⟨v,hi,Or.inr ⟨⟨hv,Or.inr ((better_iff hv.1 hu.1).mpr hle)⟩,hv.1,hsmall⟩⟩
    · exact ⟨u,hi,Or.inl hu⟩
  · intro h
    refine ⟨(h default).choose_spec.1,?_⟩
    rintro k _ ⟨u,hu,rfl⟩
    obtain ⟨v,_,hd⟩ := h (k,u)
    obtain ⟨⟨hv,hb⟩,_,hs⟩ := hd.resolve_left (not_not.mpr hu)
    exact ⟨_,⟨v,hv,rfl⟩,(better_iff hv.1 hu.1).mp (hb.resolve_left (not_not.mpr hu)),hs⟩

include r in
theorem upper (K : Type*) [Field K] : SigmaThree (PropertyAt K P) := by
  apply SigmaThree.of_prim (r.primitive (ringChar K))
  intro n
  obtain ⟨x,hx⟩ := glb_exists K (ofNat Instance n)
  rw [← r.iff_at ((certificate_glb K _ x).mp hx)]
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [hx.unique hy]
  · exact fun h => ⟨x,hx,h⟩

end RootTest
end
end RankUniversal.Postfix
