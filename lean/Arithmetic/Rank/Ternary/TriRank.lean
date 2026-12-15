import Arithmetic.Rank.Ternary.TriDecode
import Arithmetic.Rank.Ternary.TriModel

/-!
# Arithmetic at the absolute baseline three

At every size and in every field, fitting rank 3N is equivalent to solving
the entire circuit. If each gate fails by rank at most d on one assignment,
the graph fits in rank at most 3N+d. The bound uses the maximum of the
individual errors.
-/

namespace RankGap.Ternary

open Module Transfer

noncomputable section

variable {Γ E K : Type*} [Field K] [Fintype Γ] [Fintype E] {N d : ℕ}

def atomEquiv (Γ : Type*) : Atom Γ ≃ (Bool ⊕ Γ) where
  toFun
    | .zero => .inl false
    | .one => .inl true
    | .var x => .inr x
  invFun
    | .inl false => .zero
    | .inl true => .one
    | .inr x => .var x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (b|x); cases b <;> rfl; rfl

def nodeEquiv (Γ E : Type*) :
    Node Γ E ≃ (Graph922.Slot ⊕ Atom Γ ⊕ Atom Γ ⊕ Atom Γ ⊕ E ⊕ E ⊕ E) where
  toFun
    | .fixed l => .inl l
    | .master x => .inr (.inl x)
    | .reader1 x => .inr (.inr (.inl x))
    | .reader2 x => .inr (.inr (.inr (.inl x)))
    | .primary i => .inr (.inr (.inr (.inr (.inl i))))
    | .calibrate i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .column i => .inr (.inr (.inr (.inr (.inr (.inr i)))))
  invFun := Sum.elim Node.fixed (Sum.elim Node.master (Sum.elim Node.reader1
    (Sum.elim Node.reader2 (Sum.elim Node.primary (Sum.elim Node.calibrate Node.column)))))
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_|_|_|_|_|_|_) <;> rfl

theorem node_count : Fintype.card (Node Γ E) = 31 + 3*Fintype.card Γ + 3*Fintype.card E := by
  rw [Fintype.card_congr (nodeEquiv Γ E)]
  simp only [Graph922.Slot,Axis,Fintype.card_sum,Fintype.card_fin,
    show Fintype.card Graph922.Body = 22 by decide,Fintype.card_congr (atomEquiv Γ),
    Fintype.card_bool]
  omega

variable (D : Circuit Γ E)

def Solvable (K : Type*) [Field K] (N : ℕ) :=
  ∃ X : Γ → End K (Fin N → K), Sat D X

theorem below {r : ℕ} (hr : r ∈ Graph922.rankSet K (graph D) N) : 3*N ≤ r := by
  obtain ⟨M,fit,rfl⟩ := hr
  have h := (fits_iff.mp (factor_matches M fit)).lower
  rwa [finrank_pi,Fintype.card_fin,factor_size] at h

theorem recover (hr : 3*N ∈ Graph922.rankSet K (graph D) N) : Solvable D K N := by
  obtain ⟨M,fit,eq⟩ := hr
  exact (fits_iff.mp (factor_matches M fit)).solution
    (by rw [factor_size,finrank_pi,Fintype.card_fin,eq])

theorem above (X : Γ → End K (Fin N → K)) (app : Approx D X d) :
    ∃ r ∈ Graph922.rankSet K (graph D) N, r ≤ 3*N+d := by
  let S := Fin d → K
  have h (i : E) : rk ((D i).residual X) ≤ finrank K S := by
    rw [finrank_pi,Fintype.card_fin]
    exact app i
  choose α β fix using fun i => correction _ (h i)
  obtain ⟨M,fit,bd⟩ := upper_from_factors (N:=N) _ (Model.fits D X α β fix)
    (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨M.rank,⟨M,fit,rfl⟩,?_⟩
  simp only [Space,S,finrank_prod,finrank_pi,Fintype.card_fin] at bd
  omega

theorem exact_profile (sol : Solvable D K N) :
    IsLeast (Graph922.rankSet K (graph D) N) (3*N) := by
  obtain ⟨X,sat⟩ := sol
  have a : Approx D X 0 := by intro i; rw [sat i,rk_zero]
  obtain ⟨r,hr,b⟩ := above D X a
  have eq := le_antisymm (below D hr) (by simpa using b)
  exact ⟨eq.symm ▸ hr,fun _ h => below D h⟩

theorem exact_iff : 3*N ∈ Graph922.rankSet K (graph D) N ↔ Solvable D K N :=
  ⟨recover D,fun h => (exact_profile D h).1⟩

theorem failed_profile (no : ¬ Solvable D K N)
    (approx : ∃ X : Γ → End K (Fin N → K), Approx D X 1) :
    IsLeast (Graph922.rankSet K (graph D) N) (3*N+1) := by
  have lower (r : ℕ) (hr : r ∈ Graph922.rankSet K (graph D) N) : 3*N+1 ≤ r :=
    Nat.succ_le_of_lt (lt_of_le_of_ne (below D hr) (fun e => no (recover D (e.symm ▸ hr))))
  obtain ⟨X,app⟩ := approx
  obtain ⟨r,hr,b⟩ := above D X app
  exact ⟨(le_antisymm b (lower r hr)) ▸ hr,fun r h => lower r h⟩

end
end RankGap.Ternary
