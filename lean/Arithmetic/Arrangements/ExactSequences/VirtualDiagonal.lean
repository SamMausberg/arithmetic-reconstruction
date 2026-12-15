import Arithmetic.Arrangements.ExactSequences.VirtualEnumerable

/-!
The diagonal step works for every sound enumerable collection of
certificates, and for soundness in just one field per accepted instance.
-/
noncomputable section
namespace Virtual
open RankHom RankUniversal Encodable Denumerable
open Nat.Partrec (Code)

theorem self_test {P : ℕ → Prop} (hp : REPred P) : ∃ e, Halt e ↔ P e := by
  obtain ⟨g,hg,he⟩ := reduces_halt hp
  have h : Computable (fun c : Nat.Partrec.Code =>
      ofNat Nat.Partrec.Code (g (encode c))) :=
    (Computable.ofNat _).comp (hg.comp Computable.encode)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.fixed_point h
  refine ⟨encode c, ?_⟩
  rw [he,Halt,Halt,ofNat_encode,hc]

universe u

def Uniform (s : RankHom.Code) := ∀ (K : Type u) [Field K], Dominates K s
def Somewhere (s : RankHom.Code) := ∃ (K : Type) (_ : Field K), Dominates K s

theorem diagonal {f : ℕ → RankHom.Code} (hf : Computable f)
    (hr : ∀ e, Somewhere (f e) → ¬Halt e)
    (hu : ∀ e, ¬Halt e → Uniform.{u} (f e)) {P : RankHom.Code → Prop}
    (hp : REPred P) (hs : ∀ s, P s → Somewhere s) :
    ∃ e, ¬Halt e ∧ Uniform.{u} (f e) ∧ ¬P (f e) := by
  obtain ⟨e,h⟩ := self_test (re_precompose hp hf)
  have hn : ¬Halt e := fun he => hr e (hs _ (h.mp he)) he
  exact ⟨e,hn,hu e hn,fun h' => hn (h.mpr h')⟩

def Excluded (s : RankHom.Code) := ∀ (K : Type u) [Field K], ¬Stable K s

universe v
theorem separation {f : ℕ → RankHom.Code} (hf : Computable f)
    (hr : ∀ e, Somewhere (f e) → ¬Halt e)
    (hu : ∀ e, ¬Halt e → Uniform.{u} (f e)) :
    ∃ s, Uniform.{u} s ∧ ¬Seen s ∧ Excluded.{v} s := by
  obtain ⟨e,_,h,hn⟩ := diagonal hf hr hu seen_re (fun _ => seen_sound)
  exact ⟨f e,h,hn,fun _ _ h' => hn (stable_seen h')⟩

end Virtual
