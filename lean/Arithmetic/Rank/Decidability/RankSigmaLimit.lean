import Arithmetic.Rank.Decidability.RankSigmaApproximation

/-!
The complement of non-totality is not Σ²₀, by the recursion theorem.
Consequently even a limit-computable bound cannot majorize the last
firing time on all eventually silent inputs to a universal box.
-/
namespace RankUniversal
open Encodable Denumerable Primrec
open Nat.Partrec (Code)
noncomputable section

theorem nonTotal_strict : ¬ SigmaTwo (fun e => ¬NonTotal e) := by
  intro h
  obtain ⟨f,hf,he⟩ := reduces_nonTotal h
  obtain ⟨c,hc⟩ := Code.fixed_point ((Computable.ofNat Code).comp (hf.comp Computable.encode))
  have h' := he (Encodable.encode c)
  unfold NonTotal at h'
  simp only [ofNat_encode,hc] at h'
  exact not_iff_self h'

def LimitComputable (b : ℕ → ℕ) :=
  ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ n, ∃ t, ∀ u ≥ t, g n u = b n

theorem limit_of_computable {b : ℕ → ℕ} (h : Computable b) : LimitComputable b :=
  ⟨fun n _ => b n,(h.comp Computable.fst).to₂,fun _ => ⟨0,fun _ _ => rfl⟩⟩

theorem LimitComputable.comp {b f : ℕ → ℕ} (hb : LimitComputable b) (hf : Computable f) :
    LimitComputable (fun n => b (f n)) := by
  obtain ⟨g,hg,h⟩ := hb
  exact ⟨fun n u => g (f n) u,(hg.comp (hf.comp Computable.fst) Computable.snd).to₂,
    fun n => h _⟩

namespace Box
variable {d : Box Unit} {b : ℕ → ℕ}

theorem Universal.quiet (hd : d.Universal) (e : ℕ) : (d.closed e).slow.Quiet ↔ NonTotal e :=
  (d.closed e).slow_quiet.trans ((d.closed_quiet e).trans (hd e))

theorem Universal.exceeds (hd : d.Universal) (hb : LimitComputable b) :
    ∃ e j, NonTotal e ∧ b e < j ∧ (d.closed e).slow.emit j = 1 := by
  by_contra! h
  obtain ⟨g,hg,hb⟩ := hb
  apply nonTotal_strict
  let j (m : ℕ) := (Nat.unpair m).1
  let t (m : ℕ) := (Nat.unpair m).2
  refine ⟨fun z => g z.1.1 (t z.1.2 + z.2) < j z.1.2 ∧
    (d.closed z.1.1).slow.emit (j z.1.2) = 1,?_,?_⟩
  · have hh : PrimrecPred (fun z : ℕ × ℕ × ℕ => z.1 < z.2.1 ∧ z.2.2 = 1) :=
      (nat_lt.comp fst (fst.comp snd)).and (Primrec.eq.comp (snd.comp snd) (const 1))
    have he : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := fst.comp fst
    have hj : Primrec (fun z : (ℕ × ℕ) × ℕ => j z.1.2) := fst.comp (unpair.comp (snd.comp fst))
    have ht : Primrec (fun z : (ℕ × ℕ) × ℕ => t z.1.2 + z.2) :=
      nat_add.comp (snd.comp (unpair.comp (snd.comp fst))) snd
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_,(hg.comp he.to_comp ht.to_comp).pair (hj.pair (d.emit_prim.comp he hj)).to_comp,
        fun _ => Iff.rfl⟩ hh.computablePred
  · intro e
    obtain ⟨r,hr⟩ := hb e
    constructor
    · intro hn
      have hq := mt (hd.quiet e).mp hn
      unfold Machine.Quiet at hq
      push_neg at hq
      obtain ⟨i,hi,hne⟩ := hq (b e+1)
      have hone : (d.closed e).slow.emit i = 1 := by
        have := (d.closed e).slow.emit_le i
        omega
      refine ⟨Nat.pair i r,fun u => ?_⟩
      simp only [j,t,Nat.unpair_pair,hr _ (Nat.le_add_right r u)]
      exact ⟨hi,hone⟩
    · rintro ⟨m,hm⟩ hn
      obtain ⟨hlt,he⟩ := hm r
      rw [hr _ (Nat.le_add_left _ _)] at hlt
      exact h e _ hn hlt he

def Last (p : Machine ι) (j : ℕ) := p.emit j = 1 ∧ ∀ t > j, p.emit t = 0

theorem Universal.last_exceeds (hd : d.Universal) (hb : LimitComputable b) :
    ∃ e j, NonTotal e ∧ b e < j ∧ Last (d.closed e).slow j := by
  obtain ⟨e,i,hn,hi,he⟩ := hd.exceeds hb
  obtain ⟨k,hk⟩ := (hd.quiet e).mpr hn
  let P := fun j => (d.closed e).slow.emit j = 1
  have hik : i ≤ k := by
    by_contra! h
    rw [hk i h.le] at he
    contradiction
  refine ⟨e,Nat.findGreatest P k,hn,hi.trans_le (Nat.le_findGreatest (P := P) hik he),
    Nat.findGreatest_spec (P := P) hik he,?_⟩
  intro t ht
  by_cases htk : k ≤ t
  · exact hk t htk
  · by_contra h
    have hp : P t := by
      have := (d.closed e).slow.emit_le t
      unfold P
      omega
    exact ht.not_ge (Nat.le_findGreatest (P := P) (lt_of_not_ge htk).le hp)

end Box
end
end RankUniversal
