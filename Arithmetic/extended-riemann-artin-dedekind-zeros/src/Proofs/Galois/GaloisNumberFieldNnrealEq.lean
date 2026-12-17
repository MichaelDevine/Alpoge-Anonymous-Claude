module

public import Proofs.Galois.GaloisNumberFieldLog6
import Proofs.Galois.GaloisNumberFieldDist6
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureTendstoNhdsEqZero2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_10403 (w : AuxNs305.AuxNs1686 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : aux_sym_1797 → Γ} {T' : aux_sym_1797 → Δ}
    (hT : AuxNs2909 (aux_sym_352 T T')) {x x' u u' : w.W.M.F} (hx : aux_sym_34 T x) (hx' : aux_sym_34 T x') (hu : aux_sym_34 T' u)
    (hu' : aux_sym_34 T' u') (h_step_14239 : AuxNs3846 x) (h_step_46908 : AuxNs3846 x') (h_step_28530 : AuxNs3846 u) (h_step_51220 : AuxNs3846 u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ aux_sym_6129 (x ⊞₂ u) (x' ⊞₂ u') = aux_sym_6129 x x' + aux_sym_6129 u u' := by
  haveI := w.toExt.aux_lem_6289
  have hI := AuxNs1266.aux_lem_29603 hT
  have hxx' : AuxNs3846 (x ⊞₂ x') :=
    ((aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs99.aux_lem_5474 w.toAuxStruct6 T).box x ⟨hx, h_step_14239⟩ x' ⟨hx', h_step_46908⟩).2
  obtain ⟨-, hip, aux_sym_903⟩ := dist_eq_lem_155 (W := w.W) hI h_step_14239 h_step_46908 hxx' hx hx' hu hu'
  exact ⟨aux_sym_903, hip⟩

end aux_sym_10207.AuxNs4135

end
