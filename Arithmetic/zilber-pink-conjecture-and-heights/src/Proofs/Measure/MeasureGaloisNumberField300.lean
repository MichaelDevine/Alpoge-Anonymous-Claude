module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_4859 {K : Type} [Field K] (W : AuxStruct53 K) (B : aux_sym_788) : aux_sym_6440.aux_sym_9799 (B.top W) (B.aux_sym_191 W) := by
  show B.top W ⊞₂ B.aux_sym_191 W = 0
  rw [aux_sym_7494]
  exact AuxNs2796.aux_eq_zero_lem_9 B

theorem aux_lem_13110 {K : Type} [Field K] (W : AuxStruct53 K) (B : aux_sym_788) {y y' : W.M.F}
    (hy : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y) (hy' : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y') :
    aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) (y ⊞₂ y') :=
  (aux_lem_4859 W B).aux_lem_29127 hy hy'

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
