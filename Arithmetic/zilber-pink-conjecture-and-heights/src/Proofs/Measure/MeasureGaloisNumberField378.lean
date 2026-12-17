module
public import Proofs.Measure.MeasureGaloisNumberField286

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_7175 (p : aux_sym_360 L) {w : AuxNs1686 L} {N : ℕ} (Z : aux_sym_1797 → aux_sym_8728 w.D N) : aux_sym_1797 → aux_sym_7243 p.1.P :=
  fun o => p.1.ι (w.algHomDef_175 1 Z o)

end aux_sym_9833.Field.AuxNs305.AuxNs6869
