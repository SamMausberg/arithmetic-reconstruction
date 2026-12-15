import Arithmetic.Rank.Ternary.TriRaw
import Arithmetic.Rank.Ternary.TriTransfer

/-!
# Finite-size comparison at the absolute baseline three

For every polynomial matrix F, the same finite graph works over
every field and at every size. If the evaluated matrix has minimum
rank c, the fitting rank is 3N+d with d ≤ c ≤ factor(F)·d.
-/

namespace RankGap.Ternary.Raw

open NCPoly Graph922

variable {Γ σ τ : Type*} [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr Γ))
    (K : Type*) [Field K] {N c r : ℕ}

theorem nonempty : Nonempty (Label F) := ⟨.master .zero⟩

theorem bounded (hr : r ∈ rankSet K (G F) N) : 3*N ≤ r :=
  below (program F) hr

theorem from_rank (hr : r ∈ rankSet K (G F) N) :
    ∃ X : Γ → Matrix (Fin N) (Fin N) K,
      NCPoly.rank F X ≤ factor F * (r - 3*N) :=
  bottom F ((Nat.add_sub_of_le (bounded F K hr)).symm ▸ hr :
    3*N+(r-3*N) ∈ rankSet K (G F) N)

theorem membership (N : ℕ) :
    3*N ∈ rankSet K (G F) N ↔ Compile.HasSolution F K N := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := bottom F (d:=0) h
    rw [Nat.mul_zero] at hX
    exact ⟨X,(Compile.rank_zero_iff F X).mp (Nat.eq_zero_of_le_zero hX)⟩
  · rintro ⟨X,hX⟩
    obtain ⟨r,hr,b⟩ := top F X
    rw [(Compile.rank_zero_iff F X).mpr hX,Nat.add_zero] at b
    exact (le_antisymm b (bounded F K hr)) ▸ hr

theorem bounds (hc : IsLeast {r | ∃ X : Γ → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c)
    (hr : IsLeast (rankSet K (G F) N) r) :
    3*N ≤ r ∧ c ≤ factor F * (r - 3*N) ∧ r ≤ 3*N+c := by
  obtain ⟨X,hX⟩ := hc.1
  obtain ⟨r',h',b⟩ := top F X
  obtain ⟨Y,hY⟩ := from_rank F K hr.1
  rw [←hX] at b
  exact ⟨bounded F K hr.1,(hc.2 ⟨Y,rfl⟩).trans hY,(hr.2 h').trans b⟩

theorem transfer
    (hc : IsLeast {r | ∃ X : Γ → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c) :
    ∃ d, IsLeast (rankSet K (G F) N) (3*N+d) ∧ d ≤ c ∧ c ≤ factor F * d := by
  classical
  obtain ⟨X,_⟩ := hc.1
  obtain ⟨a,ha,_⟩ := top F X
  have ne : ∃ r, r ∈ rankSet K (G F) N := ⟨a,ha⟩
  let r := Nat.find ne
  have h : IsLeast (rankSet K (G F) N) r :=
    ⟨Nat.find_spec ne,fun _ hr => Nat.find_min' ne hr⟩
  obtain ⟨le,lo,hi⟩ := bounds F K hc h
  exact ⟨r-3*N,by rwa [Nat.add_sub_of_le le],by omega,lo⟩

theorem comparison (N : ℕ) :
    ∃ c d, IsLeast {r | ∃ X : Γ → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c ∧
      IsLeast (rankSet K (G F) N) (3*N+d) ∧ d ≤ c ∧ c ≤ factor F * d := by
  classical
  let S := {r | ∃ X : Γ → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X}
  have ne : ∃ r, r ∈ S := ⟨_,0,rfl⟩
  have hc : IsLeast S (Nat.find ne) :=
    ⟨Nat.find_spec ne,fun _ hr => Nat.find_min' ne hr⟩
  obtain ⟨d,hd⟩ := transfer F K hc
  exact ⟨_,d,hc,hd⟩

theorem real_bounds (hc : IsLeast {r | ∃ X : Γ → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c)
    (hr : IsLeast (rankSet K (G F) N) r) :
    (3:ℝ)*N + (c:ℝ)/factor F ≤ r ∧ (r:ℝ) ≤ 3*N+c := by
  obtain ⟨lo,b,hi⟩ := bounds F K hc hr
  refine ⟨?_,by exact_mod_cast hi⟩
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (Nat.cast_pos.mpr (factor_pos F)),mul_comm]
  rw [←Nat.cast_ofNat (n:=3),←Nat.cast_mul,←Nat.cast_sub lo]
  exact_mod_cast b

end RankGap.Ternary.Raw
