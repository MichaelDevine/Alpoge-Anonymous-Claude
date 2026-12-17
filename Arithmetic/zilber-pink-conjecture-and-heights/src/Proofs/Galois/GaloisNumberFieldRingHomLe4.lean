module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.NumberField.NumberFieldPlaceSubmodule6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.GaloisNumberFieldNs8
open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5162 (p : aux_sym_360 L) : 1 ≤ ringHomDef_152 p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (card_lt_of_ideal_lem (RingHom.ker p.1.ι) (ring_hom_mem_lem_6 p.1.ι)).1

end aux_sym_9833.Field.AuxNs305.AuxNs6869.GaloisNumberFieldNs8
