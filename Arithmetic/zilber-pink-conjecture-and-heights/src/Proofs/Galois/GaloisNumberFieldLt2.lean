module
public import Proofs.Galois.GaloisNumberFieldFinsetDefs2
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberField356
public import Proofs.Measure.MeasurableMeasureGalois13
public import Proofs.Measure.MeasureGaloisNumberField299
public import Proofs.Measure.MeasureGaloisNumberFieldLe367
public import Proofs.Measure.MeasurableMeasureGalois18
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty5
public import Proofs.Measure.MeasureGaloisNumberField257
public import Proofs.Galois.GaloisNumberFieldIdeal17
public import Proofs.Galois.GaloisNumberFieldExp5
public import Proofs.Measure.MeasureGaloisNumberFieldLe329
public import Proofs.Galois.GaloisNumberFieldAlgHomEq27
public import Proofs.Measure.MeasureIntegralNumberField16
public import Proofs.Galois.GaloisNumberField6
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq26

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305

theorem lt_of_galois_number_field_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : galoisNumberFieldDef_2 L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → primeEventuallyFilterDef_3 (idealAlgHomPrimeDef L) (primeDef_167 L) δ := by
  have h_step_46734 : logSqrtDef_2 L := aux_lem_14465 (aux_lem_11597 (L := L))
  have h_step_36235 : expLogDef_3 L := aux_lem_22505 h_step_46734
  have h_step_36301 : expNnrealDef_4 L := aux_lem_23585 (aux_lem_1271 L h_step_36235)
  have h_step_47261 : measurableExpLogDef L := aux_lem_3915 h_step_36235 (aux_lem_4145 L h_step_46734) h_step_46734
  intro δ aux_sym_6035 hδ
  exact aux_lem_17965 (L := L) hw h_step_36301 h_step_47261 (aux_lem_21055 (L := L) h_step_36301) (aux_lem_5388 (L := L) h_step_36301)
    (AuxNs6869.aux_lem_14404 (L := L) h_step_36301) δ aux_sym_6035 hδ

theorem aux_lem_15221 (h : AuxStruct208) : numberFieldDef_166 :=
  of_galois_number_field_lem_5 fun L _ _ _ δ aux_sym_6035 hδ =>
    aux_lem_32812 (aux_lem_678 L) aux_sym_6035 hδ.le
      (lt_of_galois_number_field_lem L (of_galois_number_field_lem_26 h L) δ aux_sym_6035 hδ)

end aux_sym_9833.Field.AuxNs305
