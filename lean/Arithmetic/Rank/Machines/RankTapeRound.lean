import Arithmetic.Rank.Machines.RankTapePrinter

/-!
At each invocation the child program runs to completion, then two more
steps. The answer persists, so all three threshold bits are valid at
the same update.
-/
namespace RankUniversal.Tape.Printer
noncomputable section

variable {b : Box (Fin 2)} {s i r j : ℕ} {f : ℕ → ℕ → ℕ}

def Calculates (b : Box (Fin 2)) (f : ℕ → ℕ → ℕ) :=
  b.Computes (fun x => f (x 0) (x 1))

def Next (b : Box (Fin 2)) (s i : ℕ) : ℕ → Reg b → ℕ
  | 0 => full b (s+1)
  | r+1 => clean b s (i+1) r

def word (g : ℕ → ℕ) (d : ℕ) : ℕ → Bits
  | 0 => empty
  | i+1 => push (d < g i) (word g d i)

def Written (b : Box (Fin 2)) (f : ℕ → ℕ → ℕ) (s i j : ℕ) :=
  ∀ d ≤ 2, ((writer b d).state j).work = word (f s) d i

def Same (b : Box (Fin 2)) (j k : ℕ) :=
  ∀ t, j ≤ t → t ≤ k → ∀ d ≤ 2,
    ((writer b d).state t).current = ((writer b d).state j).current

theorem Same.trans {k ℓ : ℕ} (h : Same b j k) (h' : Same b k ℓ) (hj : j ≤ k) :
    Same b j ℓ := by
  intro t ht ht' d hd
  rcases Nat.le_total t k with hk|hk
  · exact h t ht hk d hd
  · exact (h' t hk ht' d hd).trans (h k hj le_rfl d hd)

theorem round (hb : Calculates b f) (h : run b j = clean b s i r) (hw : Written b f s i j) :
    ∃ k > j, run b k = Next b s i r ∧ Written b f s (i+1) k ∧ Same b j k := by
  let y := ask s i
  obtain ⟨n,hn,hf⟩ := hb y
  have hs (u : ℕ) (hu : u ≤ n) :
      (∃ a a', run b (j+u) = state b s i r 0 0 0 a a' (b.trace y u)) ∧
        ∀ d, (writer b d).state (j+u) = (writer b d).state j := by
    induction u with
    | zero => exact ⟨⟨0,0,h⟩,fun _ => rfl⟩
    | succ u ih =>
      obtain ⟨⟨a,a',ha⟩,he⟩ := ih (by omega)
      rw [← Nat.add_assoc]
      have h' := work ha
      rw [hn _ hu] at h'
      exact ⟨⟨_,_,h'⟩,fun d => (put_off ha d).trans (he d)⟩
  obtain ⟨⟨a,a',ha⟩,he⟩ := hs n le_rfl
  have h₁ := work ha
  have h₂ := work h₁
  have h₃ := (hf n le_rfl).1
  have he' (u : ℕ) (hu : n ≤ u) : b.trace y u b.answer = f s i := by
    simpa [y,ask] using (hf u hu).2
  have h₄ (d : ℕ) (hd : d ≤ 2) := put_on h₂ h₃
    (by rw [← Box.trace_succ,← Box.trace_succ,he',he'] <;> omega)
    (by rw [← Box.trace_succ,← Box.trace_succ,he',he'] <;> omega) d hd
  have hu (d : ℕ) (hd : d ≤ 2) : (writer b d).state (j+n+1+1+1) =
      ⟨word (f s) d (i+1),((writer b d).state j).current⟩ := by
    rw [h₄ d hd,put_off h₁ d,put_off ha d,he,hw d hd,word,← Box.trace_succ,
      ← Box.trace_succ,he' _ (by omega)]
  refine ⟨j+n+1+1+1,by omega,?_,fun d hd => congrArg Builder.work (hu d hd),?_⟩
  · cases r
    · exact end_stage h₂ h₃
    · exact reset h₂ h₃
  · intro t ht ht' d hd
    by_cases hk : t ≤ j+n
    · have h₅ := (hs (t-j) (by omega)).2 d
      rw [Nat.add_sub_of_le ht] at h₅
      exact congrArg Builder.current h₅
    · rcases (show t = j+n+1 ∨ t = j+n+1+1 ∨ t = j+n+1+1+1 by omega) with h|h|h
      · rw [h,put_off ha d,he]
      · rw [h,put_off h₁ d,put_off ha d,he]
      · rw [h,hu d hd]

theorem stage_finish (hb : Calculates b f) (h : run b j = clean b s i r)
    (hw : Written b f s i j) (he : i+r=s) :
    ∃ k > j, run b k = full b (s+1) ∧ Written b f s (s+1) k ∧ Same b j k := by
  induction r generalizing i j with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    exact round hb h hw
  | succ r ih =>
    obtain ⟨u,hu,h₁,h₂,h₃⟩ := round hb h hw
    obtain ⟨v,hv,h₄,h₅,h₆⟩ := ih h₁ h₂ (by omega)
    exact ⟨v,hu.trans hv,h₄,h₅,h₃.trans h₆ hu.le⟩

end
end RankUniversal.Tape.Printer
