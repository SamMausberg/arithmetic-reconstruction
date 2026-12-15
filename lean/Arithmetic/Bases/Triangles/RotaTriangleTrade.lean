import Arithmetic.Bases.Triangles.RotaTriangleTradeGreedy
import Arithmetic.Bases.Triangles.RotaTriangleTradeTable
import Arithmetic.Bases.Triangles.RotaTriangleTradePatch

/-!
# Simultaneously installing many prescribed Latin triples

Starting from disjoint reservations of the four roots for each prescribed
triple, choose six further cells per triple and perform all local trades.
-/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical

variable {G τ : Type*} [Group G] {K : ℕ} {P₀ : Set (Tri G)}
    {T : τ → Tri G} {κ : τ → Fin 3}

namespace Trade

def Valid.patch {Q : τ → G} (A : Valid K P₀ T κ Set.univ Q)
    (h : Ready K P₀ T κ) : Patch T P₀ where
  support t := (site T κ t).support (Q t)
  change t := (site T κ t).change (Q t)
  sub t := (site T κ t).support_sub _
  avoid t := by
    apply Set.disjoint_left.2
    rintro p (hr | hh) hp
    · exact Set.disjoint_left.1 (h.avoid t) hr hp
    exact Set.disjoint_left.1 (A.avoid t (Set.mem_univ t)) hh (.inl hp)
  separate := by
    intro t u htu
    apply Set.disjoint_left.2
    rintro p (hr | hh) (hr' | hh')
    · exact Set.disjoint_left.1 (h.disjoint htu) hr hr'
    · exact Set.disjoint_left.1 (A.avoid u (Set.mem_univ u)) hh'
        (.inr (Set.mem_iUnion.2 ⟨t,hr⟩))
    · exact Set.disjoint_left.1 (A.avoid t (Set.mem_univ t)) hh
        (.inr (Set.mem_iUnion.2 ⟨u,hr'⟩))
    exact Set.disjoint_left.1
      (A.separate t (Set.mem_univ t) u (Set.mem_univ u) htu) hh hh'
  target t := by
    simpa only [Site.site_target] using (A.good t (Set.mem_univ t)).target_mem
  cover t := (A.good t (Set.mem_univ t)).cover

end Trade

/-- A signed group square with the specified root reservations admits
all the target triples while keeping the protected reference triangles. -/
theorem Ready.install [Fintype G] [Fintype τ]
    (h : Ready K P₀ T κ) {χ : G → Bool} (sign : Signed χ)
    (small : 10 * Nat.card τ ≤ K^2) (lo : 100 ≤ K)
    (hi : 1200*K ≤ Fintype.card G) (old : P₀ ⊆ reference) :
    ∃ L : Set (Tri G), Square L ∧ P₀ ⊆ L ∧ Set.range T ⊆ L ∧
      Disjoint P₀ (Set.range T) ∧ Function.Injective T := by
  obtain ⟨_,A⟩ := Trade.greedy h sign small lo hi Set.univ
  exact (A.patch h).install old

end Rota.Triangle
