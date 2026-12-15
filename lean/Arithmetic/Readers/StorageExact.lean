import Arithmetic.Readers.StoragePairBanks

/-!
Optimal linear fixed-address storage for any four reader kernels.
The matching lower bound holds in the full adaptive model.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Upper
variable [FiniteDimensional K V]
variable {A B D E H P Q R X Y Z : Submodule K V}

lemma Packed.store (k : Packed H A B D E P Q R X Y Z) (h : H = deep A B D E) :
    CanStore (dimV K V - rd H + totalRest A B D E - savedPairs H P Q R X Y Z)
      (fun S => Detect S ⊤ A ∧ Detect S ⊤ B ∧ Detect S ⊤ D ∧ Detect S ⊤ E) := by
  have pairs := ((((k.ab.store.add k.ad.store).add k.ae.store).add k.bd.store).add
    k.be.store).add k.de.store
  have left := store_last h k.ab k.ad k.ae k.gapA
  have second := store_last (h.trans (deep12 _ _ _ _)) k.ab.swap k.bd k.be k.gapB
  have third := store_last ((h.trans (deep23 _ _ _ _)).trans (deep12 _ _ _ _))
    k.ad.swap k.bd.swap k.de k.gapD
  have fourth := store_last (((h.trans (deep34 _ _ _ _)).trans (deep23 _ _ _ _)).trans
    (deep12 _ _ _ _)) k.ae.swap k.be.swap k.de.swap k.gapE
  have last := ((left.add second).add third).add fourth
  apply (((store_triples h).add pairs).add last).rearrange
  · unfold totalRest savedPairs lastCost
    linarith
  · rintro S ⟨⟨⟨a,b,d,e⟩,⟨⟨⟨⟨⟨⟨ap,bp⟩,⟨aq,dq⟩⟩,⟨ar,er⟩⟩,⟨bx,dx⟩⟩,⟨by',ey⟩⟩,⟨dz,ez⟩⟩⟩,
      ⟨⟨⟨la,lb⟩,ld⟩,le⟩⟩
    exact ⟨Serve.finish a ap aq ar la,Serve.finish b bp bx by' lb,
      Serve.finish d dq dx dz ld,Serve.finish e er ey ez le⟩

theorem four_upper (A B D E : Submodule K V) :
    ∃ S : Bank K V, S.card ≤ ⌈fourRate A B D E⌉₊ ∧
      HasFixed S A ∧ HasFixed S B ∧ HasFixed S D ∧ HasFixed S E := by
  obtain ⟨P,Q,R,X,Y,Z,k,t⟩ := pack_pairs (rfl : deep A B D E = deep A B D E)
  obtain ⟨S,hs,a,b,d,e⟩ := (k.store rfl).attain
  exact ⟨S,by exact_mod_cast hs.trans t,a.fixed,b.fixed,d.fixed,e.fixed⟩
end Upper

variable [Fintype K] [Fintype V]

/-- The ceiling of the closed rate is attained by a bank of linear forms
and fixed addresses. Any adaptive code needs at least this many cells
by 'Adaptive.four_lower'. -/
theorem four_exact (A B D E : Submodule K V) :
    ∃ S : Bank K V, S.card = ⌈fourRate A B D E⌉₊ ∧
      HasFixed S A ∧ HasFixed S B ∧ HasFixed S D ∧ HasFixed S E := by
  obtain ⟨S,hs,a,b,d,e⟩ := four_upper A B D E
  refine ⟨S,le_antisymm hs ?_,a,b,d,e⟩
  obtain ⟨ua,pa⟩ := a
  obtain ⟨ub,pb⟩ := b
  obtain ⟨ud,pd⟩ := d
  obtain ⟨ue,pe⟩ := e
  simpa only [Fintype.card_coe] using pa.four_lower pb pd pe

end ExactStorage
end
