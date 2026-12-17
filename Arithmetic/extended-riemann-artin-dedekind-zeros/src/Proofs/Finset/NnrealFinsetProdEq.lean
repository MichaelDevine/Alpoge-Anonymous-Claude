module

public import Proofs.Measure.MeasureZmodNnrealDefs
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.NnrealFinsetNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_1052 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, AuxStruct302 w (Γ i)) (X : aux_sym_1797 → ∀ i, Γ i) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (AuxStruct302.aux_decl_151 F).Y X := by
  classical
  show AuxStruct302.auxDef_6884 (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = AuxStruct302.auxDef_6884 F X
  unfold AuxStruct302.auxDef_6884
  have h_step_37940 := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  have hN : ∀ α, AuxNs3846 ((F α).Y fun o => X o α) ∧ aux_sym_34 (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨aux_lem_25551 w.A.prod ((F α).mean _ (h_step_37940.1 α)), (F α).fix _ (h_step_37940.1 α)⟩
  obtain ⟨K, hK, h_step_38958, -⟩ := aux_mem_lem_1470 h_step_37940.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [aux_sym_4366.eq_of_finset_lem_98 hK e.symm.toEmbedding (fun i _ => h_step_38958 _)]
  rfl

end aux_sym_10207.AuxNs259.NnrealFinsetNs2
