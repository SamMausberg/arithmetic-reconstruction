import Arithmetic.Foundations.Codes.Entries23

/-!
# Which messages are determined by the public word?

Solve the first block before counting bad pairs. The description applies
to any additive code with an identity block, even with repeated seeds.
-/
namespace Openings24

open Entries23

variable {S A B T : Type*} [AddCommGroup A] [AddCommGroup B]
variable (g : S → A) (h : S → B) (L : T → A →+ B) (t : T)

def project (p : A × B) : B := p.2 - L t p.1

/-- Solving for the message leaves exactly one equation on the seed. -/
theorem opening_iff (y : A × B) (s : S) (a : A) :
    observed g h L t s a = y ↔
      project L t (g s, h s) = project L t y ∧ a = y.1 - g s := by
  constructor
  · rintro rfl
    simp only [project, observed, map_add]
    constructor <;> abel
  · rintro ⟨e, rfl⟩
    simp only [project] at e
    apply Prod.ext
    · change g s + (y.1 - g s) = y.1
      abel
    · change h s + L t (y.1 - g s) = y.2
      rw [map_sub]
      calc
        _ = h s - L t (g s) + L t y.1 := by abel
        _ = y.2 := by rw [e]; abel

/-- Simultaneous agreement at every public word, with no restriction on
the number of seeds for one codeword. -/
theorem all_messages_iff :
    (∀ s w a b, observed g h L t s a = observed g h L t w b → a = b) ↔
      Set.InjOn (project L t) (Set.range (fun s => (g s, h s))) := by
  constructor
  · rintro agree _ ⟨s,rfl⟩ _ ⟨w,rfl⟩ he
    have eq := (opening_iff g h L t (g w, h w) s (g w - g s)).mpr ⟨he, rfl⟩
    have hw : observed g h L t w 0 = (g w, h w) := by simp [observed]
    have eg : g w = g s := sub_eq_zero.mp (agree _ _ _ _ (eq.trans hw.symm))
    simp only [project, eg] at he
    exact Prod.ext eg.symm (sub_left_inj.mp he)
  · intro inj s w a b e
    have h₁ := (opening_iff g h L t _ _ _).mp e
    have h₂ := (opening_iff g h L t (observed g h L t w b) w b).mp rfl
    have p := inj (Set.mem_range_self s) (Set.mem_range_self w) (h₁.1.trans h₂.1.symm)
    have eg : g s = g w := congrArg Prod.fst p
    exact h₁.2.trans (eg.symm ▸ h₂.2.symm : _)

/-- Every first block occurs once over each projected image. -/
def feasibleWords :
    {y : A × B // ∃ s a, observed g h L t s a = y} ≃
      A × Set.range (fun s => project L t (g s, h s)) where
  toFun y := (y.val.1, ⟨project L t y.val, by
    obtain ⟨s,a,e⟩ := y.property
    exact ⟨s, ((opening_iff g h L t _ _ _).mp e).1⟩⟩)
  invFun z := ⟨(z.1,z.2.val + L t z.1), by
    obtain ⟨s, e⟩ := z.2.property
    refine ⟨s, z.1 - g s, (opening_iff g h L t _ _ _).mpr ⟨?_, rfl⟩⟩
    simpa [project] using e⟩
  left_inv y := Subtype.ext (by simp [project])
  right_inv z := Prod.ext rfl (Subtype.ext (by simp [project]))

end Openings24
