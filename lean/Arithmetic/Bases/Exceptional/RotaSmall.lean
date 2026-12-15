import Arithmetic.Bases.Exceptional.RotaSmallReduction
import Arithmetic.Bases.Triangles.RotaTriangleEven

/-!
# Rota's basis conjecture for small support

The family may repeat points arbitrarily often and the matroid is
arbitrary. The proof uses the designated-rank theorem to seat rare points,
and the finite dense triangle theorem for the remaining incidences.
-/
namespace Rota

theorem Triangle.dense_decomposition {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {n d : ℕ} (G : Triangle.Graph A B C)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (hC : Fintype.card C ≤ n + d) (hC' : n ≤ Fintype.card C + d)
    (hd : 10^9*d ≤ n) (hg : G.Balanced) (hn : G.Dense n d) : G.Decomp :=
  Triangle.Graph.near Triangle.even_decomposition hA hB hC hC' hd hg hn

theorem small_support {β ι : Type*} [Fintype ι]
    (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n)
    (hm : 10^18 * (⋃ i, B i).ncard ≤ (10^18+1)*n) :
    Rearrangement M B :=
  small_support_of_triangles Triangle.even_decomposition M B hB n hι hr hm

end Rota
