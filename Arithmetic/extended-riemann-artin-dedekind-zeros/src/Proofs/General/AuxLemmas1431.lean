module

public import Proofs.Measure.MeasureEventuallyFilter28
public import Proofs.Measure.MeasureIntegralEnnrealLe
public import Proofs.Matrix.MatrixLogEnnreal14
public import Proofs.Finset.LogEnnrealFinsetLe

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_lem_12082 {C : ℝ} (hC : 90 + 96 ≤ C) : d.logNnrealFinsetDef C := by
  intro k E h₀
  refine ⟨AuxNs4651.aux_decl_515 E, AuxNs4651.aux_le_lem_4316 E,
    fun s => AuxNs4651.log_sum_le_of_finset_lem_37 d E (aux_lem_24241 d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact AuxNs4651.nnreal_finset_le_lem_3 d E ℓ h₀ hu hoff fin hz

end aux_sym_9833.AuxNs263
