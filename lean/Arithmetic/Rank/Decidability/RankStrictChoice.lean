import Arithmetic.Rank.Decidability.RankStrictQuantifiers

/-!
Constructive search on a total recursively enumerable relation. The
witness and its successful evaluation stage are searched together.
-/
namespace RankUniversal
open Primrec

variable {α : Type} [Primcodable α]

theorem re_and {P Q : α → Prop} (hp : REPred P) (hq : REPred Q) :
    REPred (fun a => P a ∧ Q a) := by
  unfold REPred at hp hq ⊢
  apply (Partrec.bind hp (hq.comp Computable.fst).to₂).of_eq
  intro a
  apply Part.ext
  intro x
  simp [Part.mem_bind_iff,Part.mem_assert_iff]

theorem re_computable_exists {P : α × ℕ → Prop} (h : ComputablePred P) :
    REPred (fun a => ∃ n, P (a,n)) := by
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp h
  let g : α → ℕ → Option ℕ := fun a n => cond (f (a,n)) (some 0) none
  have hg : Computable₂ g :=
    (hf.cond (Computable.const (some 0)) (Computable.const none)).to₂
  apply (Partrec.rfindOpt hg).dom_re.of_eq
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n,m,hm⟩
    cases he : f (a,n) with
    | true => exact ⟨n,he⟩
    | false => simp [g,he] at hm
  · rintro ⟨n,hn⟩
    exact ⟨n,0,by simp [g,hn]⟩

theorem re_choice {β : Type} [Denumerable β] {R : β × ℕ → Prop}
    (hr : REPred R) (ht : ∀ b, ∃ m, R (b,m)) :
    ∃ f : β → ℕ, Computable f ∧ ∀ b, R (b,f b) := by
  obtain ⟨g,hg,he⟩ := observation hr
  let trial (b : β) (n : ℕ) : Option ℕ :=
    cond (g (b,n.unpair.1) n.unpair.2).isSome (some n.unpair.1) none
  have hz : Computable₂ trial := by
    have h₁ : Computable (fun z : β × ℕ => z.2.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have h₂ : Computable (fun z : β × ℕ => z.2.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    exact ((option_isSome.to_comp.comp (hg.comp (Computable.fst.pair h₁) h₂)).cond
      (option_some.to_comp.comp h₁) (Computable.const none)).to₂
  have htotal (b : β) : (Nat.rfindOpt (trial b)).Dom := by
    obtain ⟨m,hm⟩ := ht b
    have hh := mt (he _).mpr (not_not.mpr hm)
    push_neg at hh
    obtain ⟨t,ht⟩ := hh
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Nat.pair m t,m,?_⟩
    cases he' : g (b,m) t with
    | none => exact False.elim (ht he')
    | some x => simp [trial,Nat.unpair_pair,he']
  let f (b : β) := (Nat.rfindOpt (trial b)).get (htotal b)
  refine ⟨f,?_,?_⟩
  · exact (Partrec.rfindOpt hz).of_eq (fun b => (Part.some_get (htotal b)).symm)
  · intro b
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (Part.get_mem (htotal b))
    change f b ∈ trial b n at hn
    cases he' : g (b,n.unpair.1) n.unpair.2 with
    | none => simp [trial,he'] at hn
    | some x =>
      have hm : f b = n.unpair.1 := by simpa [trial,he',eq_comm] using hn
      rw [hm]
      by_contra h
      rw [(he _).mp h] at he'
      contradiction

end RankUniversal
