import Arithmetic.Rank.Comparisons.RankHomShift

/-! Exact coordinates on the shifted-inclusion chain. -/
namespace RankHom.Three
open Module LinearMap
noncomputable section
open Classical
variable {K : Type*} [Field K] {Y P : Type} {m : ℕ} [Fintype P]
  (S : Ports m → Matrix Y P K)

def along (x : P → K) (i : Ports m) (p : Domain m P) : K :=
  if i = p.1 then x p.2 else 0

theorem boundary (x : Ports m → Domain m P → K) : x ∈ chain m (triple S) ↔
    (∀ (i : Fin m) (p : P), x i.succ (0,p) = 0) ∧
    (∀ (i : Fin m) (p : P), x i.castSucc (Fin.last m,p) = 0) ∧
    (∀ (i j : Fin m) (p : P), x i.succ (j.succ,p) = x i.castSucc (j.castSucc,p)) := by
  rw [in_chain]
  constructor
  · intro h
    refine ⟨fun i p => ?_,fun i p => ?_,fun i j p => ?_⟩
    · have he := congrFun (h i) (Sum.inl ((0 : Ports m).castSucc,p))
      change (0:K) + Fin.lastCases (motive := fun _ => K) 0
        (fun k => -x i.succ (k,p)) (0 : Ports m).castSucc = 0 at he
      rwa [Fin.lastCases_castSucc,zero_add,neg_eq_zero] at he
    · have he := congrFun (h i) (Sum.inl ((Fin.last m).succ,p))
      simpa [move] using he
    · have he := congrFun (h i) (Sum.inl (j.succ.castSucc,p))
      rw [Pi.add_apply,Pi.zero_apply] at he
      change Fin.cases (motive := fun _ => K) 0 (fun k => x i.castSucc (k,p)) j.succ.castSucc +
        Fin.lastCases (motive := fun _ => K) 0 (fun k => -x i.succ (k,p)) j.succ.castSucc = 0 at he
      rw [Fin.lastCases_castSucc,Fin.castSucc_succ,Fin.cases_succ,← sub_eq_add_neg] at he
      exact (sub_eq_zero.mp he).symm
  · rintro ⟨ht,hb,hs⟩ i
    funext a
    rcases a with ⟨j,p⟩ | y
    · induction j using Fin.cases with
      | zero =>
        have h0 : (0 : Ports (m+1)) = (0 : Ports m).castSucc := rfl
        rw [Pi.add_apply,Pi.zero_apply]
        change 0 + Fin.lastCases (motive := fun _ => K) 0 (fun k => -x i.succ (k,p)) (0 : Ports (m+1)) = 0
        rw [h0,Fin.lastCases_castSucc,ht,neg_zero,zero_add]
      | succ j =>
        rw [Pi.add_apply,Pi.zero_apply]
        change x i.castSucc (j,p) +
          Fin.lastCases (motive := fun _ => K) 0 (fun k => -x i.succ (k,p)) j.succ = 0
        induction j using Fin.lastCases with
        | last => rw [Fin.succ_last,Fin.lastCases_last,hb,zero_add]
        | cast j => rw [Fin.succ_castSucc,Fin.lastCases_castSucc,hs,add_neg_cancel]
    · simp [move]

def chainEquiv : (P → K) ≃ₗ[K] chain m (triple S) where
  toFun x := ⟨along x,(boundary S _).mpr (by
    refine ⟨?_,?_,?_⟩
    · intro i p
      simp [along]
    · intro i p
      simp [along,(Fin.castSucc_lt_last i).ne]
    · intro i j p
      simp [along])⟩
  invFun z := fun p => z.val 0 (0,p)
  left_inv x := by funext p; simp [along]
  right_inv z := by
    obtain ⟨ht,hb,hs⟩ := (boundary S _).mp z.property
    apply Subtype.ext
    funext i ⟨j,p⟩
    exact (line (fun a b => z.val a (b,p)) (fun i => ht i p) (fun i => hb i p)
      (fun i j => hs i j p) i j).symm
  map_add' x y := by
    apply Subtype.ext
    funext i ⟨j,p⟩
    change along (x+y) i (j,p) = along x i (j,p) + along y i (j,p)
    by_cases h : i = j <;> simp [along,h]
  map_smul' r x := by
    apply Subtype.ext
    funext i ⟨j,p⟩
    change along (r • x) i (j,p) = r • along x i (j,p)
    by_cases h : i = j <;> simp [along,h]

end
end RankHom.Three
