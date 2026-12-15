import Arithmetic.Rank.Fields.RankPrimeSystem
import Arithmetic.Rank.Machines.RankUniversalPacking

/-!
Packing, with and without the expected register values. The clock and
reader use the same product label, moving in opposite directions.
-/
namespace RankUniversal.Calendar
open Module LinearMap
open RankClock (mem_fixed)
noncomputable section

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W]

namespace System
variable {p : Schedule ι} (s : System p K W) {x y : W} {j : ℕ}

theorem back (hx : x ∈ s.clean (j+1)) (hy : y ∈ s.clean (j+1)) :
    s.J (s.U (x,y)) = (x,y) := by
  rw [s.undo x (s.clean_le _ hx) y (s.clean_le _ hy),mem_fixed.mp hx.1.1.1,mem_fixed.mp hy.1.1.1,
    s.no_start hx,s.no_start hy,sub_zero,sub_zero]

theorem earlier_clock (hx : x ∈ s.clean (j+1)) : s.Z' (s.H x) = (s.Z^j) x := by
  have hm := (time_le j).trans (budget_mono j)
  rw [mem_agree.mp hx.1.1.2,pow_succ',End.mul_apply,s.inv _ (along hx.2 hm)]

theorem earlier_weight (hx : x ∈ s.clean (j+1)) (hy : y ∈ s.clean (j+1)) :
    s.F (s.U (x,y)) = weight s.Z j (s.U (x,y)) := by
  let f := s.F.comp (s.U.comp (twice s.V))
  have hc : Intertwines (s.G.prod s.G) (twice s.Z) s.Z f :=
    fun z hz => s.commF _ hz.1 _ hz.2
  have he := hc.move_diff (pair_orbit hx.2 hy.2) ((deg_le j).trans (budget_mono j))
  rw [twice_weight,twice_pow,twice_apply,twice_apply] at he
  have hf : f (weight s.Z (j+1) x,weight s.Z (j+1) y) = s.F (s.U (x,y)) := by
    unfold f
    rw [comp_apply,comp_apply,twice_apply,s.weight_cancel hx,s.weight_cancel hy]
  have hg : f (((s.Z^(j+1)) x,(s.Z^(j+1)) y) - (x,y)) = s.U (x,y) := by
    rw [← mem_agree.mp hx.1.1.2,← mem_agree.mp hy.1.1.2]
    exact (s.weightClock x (s.clean_le _ hx) y (s.clean_le _ hy)).symm
  rw [hf,hg] at he
  exact he.symm

theorem into (hx : x ∈ s.clean (j+1)) (hy : y ∈ s.clean (j+1)) :
    s.U (x,y) ∈ s.level j := by
  have gx := s.clean_le _ hx
  have gy := s.clean_le _ hy
  refine ⟨⟨mem_fixed.mpr (s.active x gx y gy),mem_agree.mpr ?_⟩,
    mem_agree.mpr (s.earlier_weight hx hy)⟩
  have hc : Intertwines (s.G.prod s.G) (twice s.Z) s.Z s.U :=
    fun z hz => s.commU _ hz.1 _ hz.2
  have hm := (time_le j).trans (budget_mono j)
  have he := hc.power (pair_orbit hx.2 hy.2) (Nat.le_of_succ_le hm)
  rw [twice_pow,twice_apply] at he
  rw [s.clock _ gx _ gy,s.earlier_clock hx,s.earlier_clock hy,he]

section Step
variable {κ : Type*} {m : ℕ} {q : Machine κ} {f : ι → κ}
    (r : p.Tracks m q f) [CharP K m]

theorem advance (h : x ∈ s.good r j) (i : ι) :
    twice (s.X i) (s.J x) = twice (s.Z^(q.run (j+1) (f i))) (s.J x) := by
  have he (a : Rule ι) := Rule.action h.1.1.2 s.inv (mem_agree.mp h.1.1.1.1.2)
    (a := q.run j ∘ f) (fun k => q.bounded j (f k))
    (fun k => mem_agree.mp ((Submodule.mem_iInf _).mp h.1.2 k))
    (s.test_on_good r h) a
  have hx : p.op s.Z s.Z' s.H s.Q s.X s.B i x = (s.Z^(q.run (j+1) (f i))) x := by
    rw [r.step,Schedule.next,Schedule.op,add_apply,End.mul_apply,End.mul_apply,sub_apply,
      End.one_apply,s.event_on_good r h]
    split <;> simp only [sub_self,sub_zero,map_zero,add_zero,zero_add] <;> apply he
  have hc : Intertwines s.G s.Z (twice s.Z) s.J := s.commJ
  have hp := hc.power h.1.1.2 ((q.bounded (j+1) (f i)).trans (time_le j))
  rw [twice_pow] at hp
  rw [s.step _ _ (s.clean_le _ h.1.1),hx]
  exact hp

theorem transfer_good (hx : x ∈ s.clean (j+1)) (hy : y ∈ s.clean (j+1))
    (h : s.U (x,y) ∈ s.good r j) : x ∈ s.good r (j+1) ∧ y ∈ s.good r (j+1) := by
  have hh (i : ι) := s.advance r h i
  simp only [s.back hx hy,twice_apply,Prod.mk.injEq] at hh
  have hm : s.O (s.U (x,y)) = ((j+1:ℕ):K) • s.U (x,y) := mem_agree.mp h.2
  have hu : s.O (s.U (x,y)) + s.U (x,y) = ((j+1+1:ℕ):K) • s.U (x,y) := by
    rw [hm,Nat.cast_add (j+1) 1,Nat.cast_one,add_smul,one_smul]
  have hw := s.stepO _ (s.clean_le _ h.1.1)
  rw [hu,map_smul,s.back hx hy,twice_apply] at hw
  exact ⟨⟨⟨hx,(Submodule.mem_iInf _).mpr (fun i => mem_agree.mpr (hh i).1)⟩,
       mem_agree.mpr (congrArg Prod.fst hw)⟩,
    ⟨⟨hy,(Submodule.mem_iInf _).mpr (fun i => mem_agree.mpr (hh i).2)⟩,
       mem_agree.mpr (congrArg Prod.snd hw)⟩⟩

end Step

theorem next_weight (hx : x ∈ s.reader j ⊓ orbit s.G s.Z (budget j)) :
    s.T (s.Z (s.L x) - x) = weight s.Z (j+1) x := by
  have hc : Intertwines s.G s.Z s.Z s.T := s.commT
  have hp := hc.power hx.2 (time_le j)
  have hw : Intertwines (⊤ : Submodule K W) s.Z s.Z (weight s.Z j) := by
    intro v _
    have hm : Commute (weight s.Z j) s.Z := by
      clear hx hp
      induction j with
      | zero => exact Commute.one_left _
      | succ k ih =>
        rw [weight]
        exact ih.mul_left (((Commute.refl _).pow_left _).sub_left (Commute.one_left _))
    rw [← End.mul_apply,hm.eq,End.mul_apply]
  have hm := hw.power (x := x) (m := j+1) (fun _ _ => Submodule.mem_top) le_rfl
  rw [mem_agree.mp hx.1.1.2,← End.mul_apply,← pow_succ',map_sub,hp,mem_agree.mp hx.1.2,
    weight,End.mul_apply,sub_apply,End.one_apply,map_sub,hm]

theorem read_into (hx : x ∈ s.reader j ⊓ orbit s.G s.Z (budget j))
    (hy : y ∈ s.reader j ⊓ orbit s.G s.Z (budget j)) :
    s.R (x,y) ∈ (s.positive j).prod (s.reader (j+1)) := by
  have gx := origin hx.2 (budget_pos j)
  have gy := origin hy.2 (budget_pos j)
  have hc : Intertwines (s.G.prod s.G) (twice s.Z) (twice s.Z) s.R :=
    fun z hz => s.commR _ hz.1 _ hz.2
  have hp := hc.power (pair_orbit hx.2 hy.2) (Nat.le_of_succ_le (time_le j))
  have h₁ := hc.move (pair_orbit hx.2 hy.2) (degree_le j)
  have h₂ := hc.move (pair_orbit hx.2 hy.2) (deg_le j)
  simp only [twice_pow,twice_weight,twice_apply] at hp h₁ h₂
  have ht := s.readClock x gx y gy
  have hw := s.readWeight x gx y gy
  rw [mem_agree.mp hx.1.1.2,mem_agree.mp hy.1.1.2,hp] at ht
  rw [s.next_weight hx,s.next_weight hy,mem_agree.mp hx.1.2,mem_agree.mp hy.1.2,h₁,h₂] at hw
  refine ⟨⟨⟨⟨⟨mem_fixed.mpr (s.readA x gx y gy),mem_agree.mpr (congrArg Prod.fst ht)⟩,
    mem_agree.mpr (congrArg Prod.fst hw)⟩,mem_fixed.mpr (s.readFirst x gx y gy)⟩,
    mem_fixed.mpr (s.readSecond x gx y gy)⟩,
    ⟨⟨mem_fixed.mpr (s.readD x gx y gy),mem_agree.mpr ?_⟩,
      mem_agree.mpr (congrArg Prod.snd hw)⟩⟩
  rw [pow_succ',End.mul_apply]
  exact congrArg Prod.snd ht

end System
end
end RankUniversal.Calendar
