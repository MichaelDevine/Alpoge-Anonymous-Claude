module
public import Proofs.Measure.MeasureRingHomEventually
import Proofs.Measure.MeasureIntegralEnnrealLe
import Proofs.Matrix.MatrixLogEnnreal14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem eventually_filter_lem_42 : ∀ᶠ C in atTop, d.logNnrealFinsetDef C := by
  obtain ⟨C₀, hC₀⟩ := d.eventually_filter_lem_24.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨AuxNs4651.aux_decl_515 E, AuxNs4651.aux_le_lem_4316 E, AuxNs4651.log_sum_le_of_finset_lem_37 d E hC₀ hC h₀,
    fun u ℓ _ _ hu hoff fin hz => AuxNs4651.nnreal_finset_le_lem_3 d E ℓ h₀ hu hoff fin hz⟩

end AuxNs273
end aux_sym_4249
