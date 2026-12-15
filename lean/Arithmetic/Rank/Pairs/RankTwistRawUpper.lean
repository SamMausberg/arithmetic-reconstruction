import Arithmetic.Rank.Pairs.RankTwistRawEffective

/-!
Finite counterexamples are enumerable uniformly in the two raw binary
pairs and the characteristic. Failure in characteristic zero persists.
-/
namespace RankStar.Raw
set_option synthInstance.maxSize 4096
open RankHom RankUniversal RankIneq Primrec Filter
open RankUniversal.Calendar (FieldAt prime prime_prim)

abbrev Violation := RankIneq.Input × Postfix.Witness

def Failed (p : ℕ) (s : Code) (v : Violation) : Prop :=
  v.1 ∈ checks s ∧ Postfix.Valid p (system v.1) v.2 ∧ v.2.2.1 < v.1.2.2.1 * v.2.1

theorem fail_prim {α : Type} [Primcodable α] {p : α → ℕ} {s : α → Code} {v : α → Violation}
    (hp : Primrec p) (hs : Primrec s) (hv : Primrec v) :
    PrimrecPred fun a => Failed (p a) (s a) (v a) :=
  have ht := fst.comp hv
  have hw := snd.comp hv
  (Graphs.PR.member ht (checks_prim.comp hs)).and
    ((Calendar.Variable.vvalid hp (RankIneq.primitive.comp ht) hw).and
      (nat_lt.comp (fst.comp (snd.comp hw)) (nat_mul.comp (fst.comp (snd.comp (snd.comp ht)))
        (fst.comp hw))))

theorem failure (K : Type) [Field K] (p : ℕ) [CharP K p] (s : Code) :
    ¬Good K s ↔ ∃ v, Failed p s v := by
  rw [checklist]
  push Not
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨w,hw,hlt⟩ := (field_test K p t).mp h
    exact ⟨(t,w),ht,hw,hlt⟩
  · rintro ⟨⟨t,w⟩,ht,hw,hlt⟩
    exact ⟨t,ht,(field_test K p t).mpr ⟨w,hw,hlt⟩⟩

theorem upper (K : Type) [Field K] : REPred (fun s => ¬Good K s) :=
  (re_exists (fail_prim (const (ringChar K)) fst snd)).of_eq fun s =>
    (failure K (ringChar K) s).symm

theorem prime_upper (s : Code) : REPred fun n => ¬Good (FieldAt n) s :=
  (re_exists (fail_prim (prime_prim.comp fst) (const s) snd)).of_eq fun n =>
    (failure (FieldAt n) (prime n) s).symm

theorem same_characteristic (K L : Type) [Field K] [Field L] (p : ℕ) [CharP K p] [CharP L p]
    (s : Code) : Good K s ↔ Good L s :=
  not_iff_not.mp ((failure K p s).trans (failure L p s).symm)

theorem spreads {s : Code} (h : ¬Good ℚ s) :
    ∀ᶠ n in atTop, ¬Good (FieldAt n) s := by
  rw [checklist] at h
  push Not at h
  obtain ⟨t,ht,h⟩ := h
  filter_upwards [RankIneq.spreads h] with n hn hg
  exact hn ((checklist (FieldAt n) s).mp hg t ht)

def Universal (s : Code) := ∀ (K : Type) [Field K], Good K s

theorem universal (s : Code) : Universal s ↔ ∀ n, Good (FieldAt n) s := by
  refine ⟨fun h _ => h _,fun h K _ => ?_⟩
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hm|hm
  · let n := Calendar.index (ringChar K)
    have hi : ringChar K = prime n := (Calendar.prime_index hm).symm
    haveI : CharP K (prime n) := hi ▸ ringChar.charP K
    exact (same_characteristic (FieldAt n) K (prime n) _).mp (h n)
  · haveI : CharP K 0 := hm ▸ ringChar.charP K
    apply (same_characteristic ℚ K 0 _).mp
    by_contra hn
    obtain ⟨n,he⟩ := (spreads hn).exists
    exact he (h n)

theorem universal_upper : REPred fun s => ¬Universal s := by
  have he : PrimrecPred fun a : Code × ℕ × Violation =>
      Failed (prime a.2.1) a.1 a.2.2 :=
    fail_prim (prime_prim.comp (fst.comp snd)) fst (snd.comp snd)
  apply (re_exists he).of_eq
  intro s
  rw [universal]
  simp only [Prod.exists,not_forall,fun n => failure (FieldAt n) (prime n) s]

end RankStar.Raw
