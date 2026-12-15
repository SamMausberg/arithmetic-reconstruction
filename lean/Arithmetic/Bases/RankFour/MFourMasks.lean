import Arithmetic.Bases.RankFour.MFourDef

/-! Boolean encoding of singleton and pair ranks. -/
open Set
noncomputable section
namespace Rota.FourSlots
open Delta Resolution

/-- The 32 singleton variables and the upper triangles of four 8×8 arrays. -/
def sing (j i : ℕ) : ℕ := 1 + 8 * (j%4) + i%8
def edge (j i k : ℕ) : ℕ :=
  33 + 64 * (j%4) + 8 * min (i%8) (k%8) + max (i%8) (k%8)

/-- The bitwise union of all offered witnesses. -/
def bits (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  l.foldr (fun x n ↦ f x ||| n) 0

lemma bits_hit {l : List ℕ} {u : ℕ} (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ l)
    (h : (f x).testBit u = true) : (bits l f).testBit u = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    change (f a ||| bits l f).testBit u = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inl h
    · exact .inr (ih hx)

/-- Positive literals witnessing slot rank strictly greater than t. -/
def more (j : ℕ) (l : List ℕ) (t : ℕ) : ℕ :=
  if t = 0 then bits l fun i ↦ bit (sing j i)
  else if t = 1 then bits l fun i ↦ bits l fun k ↦
    if i = k then 0 else bit (edge j i k)
  else 0

namespace Table
variable {α : Type*} (T : Table α)

def v (z : ℕ) : Prop :=
  if z < 33 then T.Q (f4 ((z-1)/8)) {T.entry ((z-1)%8)} = 1
  else T.Q (f4 ((z-33)/64)) {T.entry ((z-33)/8%8),T.entry ((z-33)%8)} = 2

lemma v_sing (j i : ℕ) :
    T.v (sing j i) ↔ T.Q (f4 j) {T.entry i} = 1 := by
  have h : f4 ((sing j i - 1) / 8) = f4 j := by
    ext; unfold f4 sing; simp only; omega
  have h' : (sing j i - 1) % 8 = i % 8 := by unfold sing; omega
  rw [v,if_pos (show sing j i < 33 by unfold sing; omega),h,h',T.entry_mod]

lemma v_edge (j i k : ℕ) :
    T.v (edge j i k) ↔ T.Q (f4 j) {T.entry i,T.entry k} = 2 := by
  have hp : f4 ((edge j i k - 33) / 64) = f4 j := by
    ext; unfold f4 edge; simp only; omega
  have h : (edge j i k - 33) / 8 % 8 = min (i%8) (k%8) := by unfold edge; omega
  have h' : (edge j i k - 33) % 8 = max (i%8) (k%8) := by unfold edge; omega
  rw [v,if_neg (show ¬ edge j i k < 33 by unfold edge; omega),hp,h,h']
  rcases le_total (i%8) (k%8) with hle | hle
  · rw [min_eq_left hle,max_eq_right hle,T.entry_mod,T.entry_mod]
  · rw [min_eq_right hle,max_eq_left hle,T.entry_mod,T.entry_mod,pair_comm]

def points (l : List ℕ) : Set α := T.entry '' {x | x ∈ l}

lemma hit {j : ℕ} {l : List ℕ} {t : ℕ} [Finite α]
    (h : t < T.Q (f4 j) (T.points l)) :
    ∃ u, (more j l t).testBit u = true ∧ T.v u := by
  have hu := T.ok.small (f4 j) (T.points l)
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
  · obtain ⟨x,⟨i,hi,rfl⟩,hx⟩ := (T.Q _).rank_pos_iff.mp h
    refine ⟨sing j i,?_,(T.v_sing _ _).mpr hx⟩
    simp only [more,if_true]
    exact bits_hit _ hi (by simp)
  obtain ⟨x,⟨i,hi,rfl⟩,y,⟨k,hk,rfl⟩,hx⟩ := (T.Q _).rank_two_iff.mp h
  have hne : i ≠ k := fun he ↦ (T.Q _).ind_pair_ne hx (congrArg _ he)
  refine ⟨edge j i k,?_,(T.v_edge _ _ _).mpr hx⟩
  simp only [more,show (1:ℕ) ≠ 0 by decide,if_false,if_true]
  exact bits_hit _ hi (bits_hit _ hk (by simp [hne]))

end Table
end Rota.FourSlots
