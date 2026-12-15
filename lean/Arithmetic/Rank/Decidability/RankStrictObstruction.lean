import Arithmetic.Rank.Decidability.RankStrictUnion

/-!
A single 94-vertex component turns a strict rational comparison into
a weak integral one without changing the witnessing block size.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Ternary.Example94 Primrec
noncomputable section
open scoped Classical

def obstruction : GraphInput :=
  Encoder.render (Finset.univ.toList : List Label) (fun i j => decide (G.Adj i j))

theorem obstruction_profile (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) :
    IsLeast (rankSet K (graph obstruction) n) (3*n+1) := by
  have h : Lists (Finset.univ.toList : List Label) id := by intro i; simp
  have he (i j : Label) : decide (G.Adj i j) = true ↔ G.Adj i j := ⟨of_decide_eq_true,decide_eq_true⟩
  have hr := Encoder.rendered_rank (G := G) (e := fun i j => decide (G.Adj i j))
    h Function.injective_id he K n
  rw [obstruction,←hr]
  exact RankGap.Ternary.Example94.profile K hn

def repeated (s : GraphInput) : ℕ → GraphInput
  | 0 => obstruction
  | b+1 => join (repeated s b) s

theorem repeated_prim : Primrec₂ repeated := by
  have h : Primrec₂ (fun s : GraphInput => fun z : ℕ × GraphInput => join z.2 s) :=
    Primrec₂.mk (join_prim.comp (snd.comp snd) fst)
  apply (nat_rec (const obstruction) h).of_eq
  intro s b
  induction b with
  | zero => rfl
  | succ b ih => dsimp only; rw [ih]; rfl

variable {K : Type*} [Field K] {n : ℕ} {s : GraphInput}

theorem repeated_profile (hn : 0 < n) {r : ℕ} (h : IsLeast (rankSet K (graph s) n) r)
    (b : ℕ) : IsLeast (rankSet K (graph (repeated s b)) n) (3*n+1+b*r) := by
  induction b with
  | zero => simpa [repeated] using obstruction_profile K hn
  | succ b ih =>
    rw [repeated,Nat.succ_mul b r,←add_assoc]
    exact join_profile ih h

theorem rank_minimum (K : Type*) [Field K] (s : GraphInput) (n : ℕ) :
    ∃ r, IsLeast (rankSet K (graph s) n) r := by
  have h : ∃ r, r ∈ rankSet K (graph s) n := ⟨_,_,fits s K (n := n) 0,rfl⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hr => Nat.find_min' h hr⟩

theorem strict_iff (hn : 0 < n) (a b : ℕ) :
    (∃ r ∈ rankSet K (graph (repeated s b)) n, r ≤ (a+3)*n) ↔
      ∃ r ∈ rankSet K (graph s) n, b*r < a*n := by
  obtain ⟨r,hr⟩ := rank_minimum K s n
  have hx := repeated_profile hn hr b
  rw [Nat.add_mul]
  constructor
  · rintro ⟨y,hy,h⟩
    have := hx.2 hy
    exact ⟨r,hr.1,by omega⟩
  · rintro ⟨y,hy,h⟩
    have := Nat.mul_le_mul_left b (hr.2 hy)
    exact ⟨_,hx.1,by omega⟩

end
end RankUniversal.Graphs.Strict
