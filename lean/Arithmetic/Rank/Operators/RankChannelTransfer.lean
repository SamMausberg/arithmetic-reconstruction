import Arithmetic.Rank.Operators.RankChannelStates
import Arithmetic.Rank.Operators.RankChannelWeights

/-!
Preservation of the lower envelope at every amplification. The theorem
applies both to all inputs and to equal-marginal pairs of density matrices,
and to any intermediate family of admissible inputs.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
variable {I J α : Type*} [Fintype I] [Fintype J] [Fintype α]

def raw (G : Op I J) (N : ℕ) : Set ℝ :=
  {x | ∃ X : Mat (I × Fin N), 0 < X.rank ∧ x = ((amp (Fin N) G X).rank:ℝ)/X.rank}

def physical (G : Op I J) (N : ℕ) : Set ℝ :=
  {x | ∃ X : Mat (I × Fin N), Pair X ∧ 0 < X.rank ∧
    x = ((amp (Fin N) G X).rank:ℝ)/X.rank}

theorem physical_raw (G : Op I J) (N : ℕ) : physical G N ⊆ raw G N :=
  fun _ ⟨X,_,h,e⟩ => ⟨X,h,e⟩

variable (F : Selector I J)

theorem preserve (t N : ℕ) : level ℂ F N ⊆ physical (make F t) N := by
  rintro _ ⟨Y,hy,rfl⟩
  obtain ⟨a,ha,h⟩ := signal_pair Y hy
  refine ⟨_,h,?_,?_⟩
  · rw [rank_scale ha,off_rank]
    omega
  · rw [map_smul,rank_scale ha,rank_scale ha,off_rank,make_off]
    push_cast
    have h0 : (0:ℝ) < Y.rank := by exact_mod_cast hy
    field_simp

theorem reflect {t N : ℕ} (ht : Fintype.card J ≤ t) :
    ∀ x ∈ raw (make F t) N, ∃ y ∈ level ℂ F N, y ≤ x := by
  rintro _ ⟨X,hx,rfl⟩
  obtain ⟨Y,hy,h⟩ := recover F ht X hx
  refine ⟨_,⟨Y,hy,rfl⟩,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem realizes {G : SimpleGraph α} (h : Realizes ℂ G (level ℂ F))
    {t : ℕ} (ht : Fintype.card J ≤ t) {A : ℕ → Set ℝ}
    (lo : ∀ N, physical (make F t) N ⊆ A N) (hi : ∀ N, A N ⊆ raw (make F t) N) :
    Realizes ℂ G A := by
  constructor
  · exact fun d N hd hN r hr => lo N (preserve F t N (h.1 d N hd hN r hr))
  · intro N hn x hx
    obtain ⟨y,hy,he⟩ := reflect F ht x (hi N hx)
    obtain ⟨d,hd,hN,hb⟩ := h.2 N hn y hy
    exact ⟨d,hd,hN,hb.trans he⟩

abbrev Space (α : Type*) [Fintype α] :=
  Target (Index α) (Out α) (Fintype.card (Out α))

def transfer (G : SimpleGraph α) : Op (Two (Index α)) (Space α) :=
  make (build G) (Fintype.card (Out α))

theorem main (G : SimpleGraph α) :
    Channel (transfer G) ∧ Realizes ℂ G (raw (transfer G)) ∧
      Realizes ℂ G (physical (transfer G)) :=
  ⟨channel _ _,realizes _ (builds ℂ _) le_rfl (physical_raw _) (fun _ => Set.Subset.rfl),
    realizes _ (builds ℂ _) le_rfl (fun _ => Set.Subset.rfl) (physical_raw _)⟩

end
end RankChannel
