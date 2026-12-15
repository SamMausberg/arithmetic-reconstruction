import Arithmetic.Rank.Circuits.GateRender
import Arithmetic.Rank.Circuits.GateBatch
import Arithmetic.Rank.Circuits.GateCount
import Arithmetic.Rank.Profiles.RootRealUpper

/-!
# A certified primitive recursive transfer to finite numbered graphs

All choices of names, numbers of copies, vertices, and nonedges precede
the field and block size. The input is an ordinary product of lists and
natural numbers. The correctness hypotheses concern the represented
signed gates alone.
-/
namespace RankUniversal.Graphs
open NCPoly RankGap.Graph922 RankGap.Decoder RankGap.Transfer Module

namespace GateData
open Encoder

def produce (C : GateData) : GraphInput :=
  Encoder.render (tickets C (copies C)) (edge C)

theorem primitive : Primrec produce :=
  Encoder.render_prim (e := edge) (tickets_prim.comp .id copies_prim)
    (edge_prim Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

end GateData

namespace Encodes
open Encoder

variable {Γ E σ : Type*} [Fintype Γ] [Fintype E] [Fintype σ]
  {C : GateData} {P : Gates Γ E σ} (h : Encodes C P) (K : Type*) [Field K]
include h

theorem relabel (N : ℕ) :
    rankSet K (batchGraph P (GateData.copies C)) N =
    rankSet K (graph (GateData.produce C)) N :=
  rendered_rank (h.listsTicket (GateData.copies C)) (h.ticket_inj _) h.ticket_edge K N

theorem transfer {N c : ℕ}
    (lo : ∀ (A : Γ → End K (Fin N → K)) (e : ℕ), P.Approx A e →
      c ≤ (∑ i, rk (A (P.output i))) + C.2.2.2 * e)
    (hi : ∃ Y : Γ → End K (Fin N → K), P.Sat Y ∧
      (∀ i, Y (P.output i) * Y (P.output i) = Y (P.output i)) ∧
      (∑ i, rk (Y (P.output i))) = c) :
    IsLeast (rankSet K (graph (GateData.produce C)) N) (GateData.base C * N + c) := by
  rw [← h.relabel K N,h.base_eq,Nat.mul_assoc]
  obtain ⟨Y,hsat,hidem,hcost⟩ := hi
  exact (Layout.board P).upper_projection (fun _ => Y) (fun _ => Y)
    (Layout.charge P C.2.2.2 lo) h.copies_bound
    (Layout.exact_assignment P Y hsat) (fun i => Y (P.output i)) hidem
    (fun _ => rfl) (fun _ => rfl) hcost


end Encodes
end RankUniversal.Graphs
