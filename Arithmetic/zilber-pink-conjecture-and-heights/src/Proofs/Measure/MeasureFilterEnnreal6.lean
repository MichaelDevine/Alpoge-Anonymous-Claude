module

public import Proofs.Measure.MeasureIntegralTendstoExists2
import Proofs.Topology.FilterNnrealFinsetEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace AuxNs6375
variable {m : AuxNs6375 aux_sym_247} {J : auxDef_6965 aux_sym_247} {Δ : ℕ → auxDef_6965 aux_sym_247} (aux_sym_5952 : m.AuxNs424 J)
  (h : AuxNs6188 aux_sym_1917.AuxNs392 J Δ)
  {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 aux_sym_247 → M.F} (r : aux_sym_96 aux_sym_1917.AuxNs392 J M F)
include aux_sym_5952 h r
theorem AuxNs424.aux_decl_100 : AuxNs2568 aux_sym_1917.AuxNs392 F :=
  aux_sym_5952.aux_lem_30262 h r
end AuxNs6375

end aux_sym_4249
