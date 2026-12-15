import Arithmetic.Rank.Machines.RankTapeGraph
import Arithmetic.Rank.Decidability.RankStrictEnumerable

/-!
A nonnegative real is limit computable when it is the limit of a
computable sequence of nonnegative rationals, with no modulus required.
Bounded program evaluation and clipping to the quaternary mesh give an
equivalent primitive-recursive normal form on the unit interval.
-/
namespace RankUniversal.Tape
open Filter Primrec
open scoped Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)
noncomputable section

def rat (u : ℕ) : ℝ := ((Nat.unpair u).1:ℝ) / ((Nat.unpair u).2 + 1)

@[simp] theorem rat_pair (a b : ℕ) : rat (Nat.pair a b) = (a:ℝ)/(b+1) := by simp [rat]

def LimitReal (x : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Computable q ∧ Tendsto (fun i => rat (q i)) atTop (𝓝 x)

def ComputableReal (x : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Computable q ∧ ∀ i, |rat (q i) - x| ≤ 1/4^i

def Mesh (x : ℝ) (a : ℕ → ℕ) : Prop :=
  Primrec a ∧ (∀ i, a i < 4^i) ∧ Tendsto (fun i => (a i:ℝ)/4^i) atTop (𝓝 x)

theorem rate : Tendsto (fun i : ℕ => (1:ℝ)/4^i) atTop (𝓝 0) := by
  simpa only [div_pow,one_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1:ℝ)/4) (by norm_num) (by norm_num))

theorem pair_prim : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode

theorem bounded {f : ℕ → ℕ} (hf : Computable f) :
    ∃ g k : ℕ → ℕ, Primrec g ∧ Tendsto k atTop atTop ∧ ∀ᶠ i in atTop, g i = f (k i) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  have he (n : ℕ) : ∃ t, f n ∈ evaln t c n := by
    apply Code.evaln_complete.mp
    rw [hc]
    exact Part.mem_some _
  let p (t n : ℕ) := evaln t c n ≠ none
  let k (t : ℕ) := Nat.findGreatest (p t) t
  have h₁ : PrimrecRel p :=
    (Primrec.eq.comp (Code.primrec_evaln.comp ((fst.pair (const c)).pair snd))
      (const none)).not
  have hk : Primrec k := nat_findGreatest Primrec.id h₁
  have ha (n : ℕ) : ∀ᶠ t in atTop, n ≤ t ∧ p t n := by
    obtain ⟨u,hu⟩ := he n
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop u] with t hn ht
    refine ⟨hn,?_⟩
    have h' : evaln t c n = some (f n) := Code.evaln_mono ht hu
    simp [p,h']
  refine ⟨fun t => (evaln t c (k t)).getD 0,k,?_,tendsto_atTop.mpr ?_,?_⟩
  · exact option_getD.comp (Code.primrec_evaln.comp
      ((Primrec.id.pair (const c)).pair hk)) (const 0)
  · intro n
    exact (ha n).mono (fun t ht => Nat.le_findGreatest ht.1 ht.2)
  · filter_upwards [ha 0] with t ht
    have ht' : evaln t c (k t) ≠ none := Nat.findGreatest_spec (P:=p t) ht.1 ht.2
    cases h : evaln t c (k t) with
    | none => contradiction
    | some y =>
      have hy : y ∈ c.eval (k t) := Code.evaln_sound h
      rw [hc] at hy
      exact Part.mem_some_iff.mp hy

def clip (t u : ℕ) := min (4^t - 1) ((4^t*(Nat.unpair u).1)/((Nat.unpair u).2+1))

theorem clip_prim : Primrec₂ clip := Primrec₂.mk <|
  nat_min.comp (nat_sub.comp (Box.power_four.comp fst) (const 1))
    (nat_div.comp (nat_mul.comp (Box.power_four.comp fst) (fst.comp (unpair.comp snd)))
      (succ.comp (snd.comp (unpair.comp snd))))

theorem clip_lt (t u : ℕ) : clip t u < 4^t :=
  (min_le_left _ _).trans_lt (Nat.sub_lt (by positivity) Nat.one_pos)

theorem clip_bound (t u : ℕ) :
    min 1 (rat u) - 1/4^t ≤ (clip t u:ℝ)/4^t ∧ (clip t u:ℝ)/4^t ≤ min 1 (rat u) := by
  let D := 4^t
  let a := (Nat.unpair u).1
  let b := (Nat.unpair u).2+1
  have hd : 1 ≤ D := by unfold D; exact Nat.one_le_pow _ _ (by decide)
  have hb : 0 < b := Nat.succ_pos _
  have hu : rat u = (a:ℝ)/b := by simp [rat,a,b]
  rw [hu]
  change min 1 ((a:ℝ)/b) - 1/4^t ≤ ((min (D-1) (D*a/b):ℕ):ℝ)/4^t ∧ _
  have hD : (4:ℝ)^t = D := by simp [D]
  change _ ∧ ((min (D-1) (D*a/b):ℕ):ℝ)/4^t ≤ _
  rw [hD,Nat.cast_min,← min_div_div_right (Nat.cast_nonneg _),← min_sub_sub_right]
  have h₀ : ((D-1:ℕ):ℝ)/D = 1-1/D := by
    rw [Nat.cast_sub hd,Nat.cast_one,sub_div,div_self (Nat.cast_ne_zero.mpr (by omega))]
  rw [h₀]
  have h₁ : (a:ℝ)/b - 1/D ≤ ((D*a/b:ℕ):ℝ)/D := by
    have hm : (D:ℝ)*a ≤ (↑(D*a/b):ℝ)*b + b :=
      by exact_mod_cast (Nat.lt_div_mul_add (a:=D*a) hb).le
    field_simp
    linarith only [hm]
  have h₂ : ((D*a/b:ℕ):ℝ)/D ≤ (a:ℝ)/b := by
    have hm : (↑(D*a/b):ℝ)*b ≤ (D:ℝ)*a := by exact_mod_cast Nat.div_mul_le_self (D*a) b
    field_simp
    linarith only [hm]
  exact ⟨min_le_min le_rfl h₁,min_le_min (sub_le_self _ (by positivity)) h₂⟩

theorem mesh {x : ℝ} (hx : x ≤ 1) (h : LimitReal x) : ∃ a, Mesh x a := by
  obtain ⟨q,hq,hl⟩ := h
  obtain ⟨g,k,hg,hk,he⟩ := bounded hq
  have hn : Tendsto (fun t => min 1 (rat (g t))) atTop (𝓝 x) := by
    have hi := (hl.comp hk).congr' (show (fun t => rat (q (k t))) =ᶠ[atTop]
      (fun t => rat (g t)) from he.mono (fun _ h => congrArg rat h.symm))
    simpa only [min_eq_right hx] using (tendsto_const_nhds (x:=(1:ℝ))).min hi
  have hm := hn.sub rate
  rw [sub_zero] at hm
  exact ⟨fun i => clip i (g i),clip_prim.comp Primrec.id hg,fun _ => clip_lt _ _,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hm hn (fun i => (clip_bound i _).1)
      (fun i => (clip_bound i _).2)⟩

theorem rat_quaternary (a k : ℕ) :
    rat (Nat.pair a (4^k-1)) = (a:ℝ) / 4^k := by
  rw [rat_pair,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]

theorem Mesh.limit {x : ℝ} {a : ℕ → ℕ} (h : Mesh x a) : LimitReal x := by
  refine ⟨fun i => Nat.pair (a i) (4^i-1),
    (pair_prim.comp h.1 (nat_sub.comp Box.power_four (const 1))).to_comp,?_⟩
  simp only [rat_quaternary]
  exact h.2.2

end
end RankUniversal.Tape
