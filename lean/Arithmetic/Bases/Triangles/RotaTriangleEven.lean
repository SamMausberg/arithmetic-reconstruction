import Arithmetic.Bases.Triangles.RotaTriangleStripFinish
import Arithmetic.Bases.Triangles.RotaTriangleStripIndex
import Arithmetic.Bases.Triangles.RotaTriangleResidual
import Arithmetic.Bases.Triangles.RotaTriangleReference
import Arithmetic.Bases.Triangles.RotaTriangleDihedral
import Arithmetic.Bases.Triangles.RotaTrianglePlace
import Arithmetic.Bases.Triangles.RotaTriangleTrade
import Mathlib.Tactic.Ring

/-!
# Finite dense triangle decomposition in even order

Index the reference Latin square to keep the initial deletion sparse.
Fill the residual edges by a signed collection, realize the positive
faces by disjoint trades, then replace them by the negative faces.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle

theorem sparse_decomp {Γ : Type} [Group Γ] [Fintype Γ] {χ : Γ → Bool}
    {G R : Graph Γ Γ Γ} {P : Set (Tri Γ)} {n d K : ℕ}
    (hs : Signed χ) (hn : Fintype.card Γ = n)
    (lo : 100 ≤ K) (hi : 1200*K ≤ n) (hgap : 100*n*d ≤ K^2)
    (res : Residual n d K reference G R P) : G.Decomp := by
  obtain ⟨I,inst,W,hI,hw⟩ := Strip.indexing Γ R K res.balanced res.da res.db res.dc
  have hvol : 50 * Nat.card I ≤ K^2 := by
    have hu := hI.trans_le res.count
    have he : 50 * (2*n*d) = 100*n*d := by ring
    exact (Nat.mul_le_mul_left 50 hu).trans (he.trans_le hgap)
  have hH := W.small hw hvol
  have hi' : 1200*K ≤ Fintype.card Γ := hi.trans_eq hn.symm
  obtain ⟨f,hf,κ,hκ⟩ := installation Γ W.faces (Strip.start 1) P K
    (W.fixed_start _) hH lo hi' res.load
  obtain ⟨L,hL,hp,ht,hd,hinj⟩ := hκ.install hs hH.total lo hi' res.incl
  exact Strip.close res hL hp ht hd hinj (W.ab hw hf) (W.bc hw hf) (W.ca hw hf)

theorem even_decomposition : EvenAssertion := by
  intro n d he hn hd G hb hg
  let K := n / 1200
  have hlo : 100 ≤ K := by unfold K; omega
  have hhi : 1200 * K ≤ n := by unfold K; omega
  have hnk : n ≤ 1201*K := by unfold K; omega
  have hgap : 100*n*d ≤ K^2 := by
    have h₁ := Nat.mul_le_mul_left n hd
    have h₂ := Nat.mul_le_mul hnk hnk
    rw [← Nat.mul_assoc, Nat.mul_comm n (150000000), Nat.mul_assoc] at h₁
    rw [Nat.mul_mul_mul_comm] at h₂
    rw [Nat.mul_assoc,sq]
    omega
  obtain ⟨Γ,g,fin,χ,hΓ,hχ⟩ := exists_signed he (by omega)
  obtain ⟨a,b,c,R,P,hR⟩ := residual Γ n d K reference G reference_square hΓ hb hg
    hlo hhi hgap
  exact Graph.decomp_of_pull a b c (sparse_decomp hχ hΓ hlo hhi hgap hR)

end Rota.Triangle
