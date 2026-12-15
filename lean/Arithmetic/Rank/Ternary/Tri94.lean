import Arithmetic.Rank.Ternary.TriSwitchBase

/-!
# An explicit all-fields graph of fractional Haemers bound three

Its minimum fitting rank is exactly 3N+1 at every positive integer size.
The graph has 94 vertices, independent of the field.
-/
namespace RankGap.Ternary

open Module Transfer

theorem rate_three {α : Type*} [Fintype α] (G : SimpleGraph α)
    (K : Type*) [Field K]
    (lower : ∀ n : ℕ, 0 < n → ∀ r ∈ Graph922.rankSet K G n, 3*n ≤ r)
    (upper : ∀ n : ℕ, 0 < n → ∃ r ∈ Graph922.rankSet K G n, r ≤ 3*n+1) :
    Graph922.fractionalHaemers K G = 3 := by
  have base : IsGLB (Graph922.ratios K G) 3 := by
    constructor
    · rintro _ ⟨n,hn,r,hr,rfl⟩
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mpr (by
        exact_mod_cast lower n hn r hr)
    · intro x h
      by_contra bad
      have pos : 0 < x-3 := sub_pos.mpr (lt_of_not_ge bad)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
      obtain ⟨r,hr,b⟩ := upper (n+1) (Nat.succ_pos _)
      have hx : x ≤ (r:ℝ)/((n+1:ℕ):ℝ) := h ⟨n+1,Nat.succ_pos _,r,hr,rfl⟩
      have le : (r:ℝ) / ((n+1:ℕ):ℝ) ≤ 3 + 1/((n+1:ℕ):ℝ) := by
        have hp : 0 < ((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        apply (div_le_iff₀ hp).mpr
        rw [add_mul,div_mul_cancel₀ _ hp.ne']
        exact_mod_cast b
      rw [Nat.cast_succ] at hx le
      exact (not_lt_of_ge (hx.trans le)) ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hn))
  obtain ⟨r,hr,_⟩ := upper 1 (by decide)
  exact base.csInf_eq ⟨(r:ℝ)/((1:ℕ):ℝ),1,by decide,r,hr,rfl⟩

namespace Example94

abbrev Label := Node Switch.Var Switch.Test
def system : Circuit Switch.Var Switch.Test := Switch.gates id .one
def G : SimpleGraph Label := graph system

theorem vertices : Fintype.card Label = 94 := by
  rw [node_count]
  decide

variable (K : Type*) [Field K] {N : ℕ}

theorem impossible (hN : 0 < N) : ¬Solvable system K N := by
  letI : NeZero N := ⟨hN.ne'⟩
  rintro ⟨Y,h⟩
  exact one_ne_zero (Switch.force_zero id .one Y h)

theorem profile (hN : 0 < N) : IsLeast (Graph922.rankSet K G N) (3*N+1) :=
  failed_profile system (impossible K hN)
    ⟨Switch.enabled K N,Switch.allow_one hN (fun _ => rfl) rfl⟩

theorem value : Graph922.fractionalHaemers K G = 3 :=
  rate_three G K (fun _ _ _ h => below system h)
    (fun n hn => ⟨3*n+1,(profile K hn).1,le_rfl⟩)

theorem unattained : Graph922.fractionalHaemers K G ∉ Graph922.ratios K G := by
  rw [value]
  rintro ⟨n,hn,r,hr,e⟩
  have a : 3*n < r := (profile K hn).2 hr
  have b : (3:ℝ) < (r:ℝ)/(n:ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mpr (by exact_mod_cast a)
  exact b.ne e

theorem universal :
    ∃ H : SimpleGraph Label, ∀ (F : Type*) [Field F],
      (∀ n : ℕ, 0 < n → IsLeast (Graph922.rankSet F H n) (3*n+1)) ∧
      Graph922.fractionalHaemers F H = 3 ∧
      Graph922.fractionalHaemers F H ∉ Graph922.ratios F H :=
  ⟨G,fun F _ => ⟨fun _ h => profile F h,value F,unattained F⟩⟩

end Example94
end RankGap.Ternary
