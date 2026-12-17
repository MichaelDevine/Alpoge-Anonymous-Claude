module
public import Proofs.Measure.MeasurableMeasureIntegral17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory

private lemma norm_ennreal_eq_of_complex_lem_3 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem aux_lem_30434 : auxDef_8398 := by
  intro h_step_49761 hCA h_step_24403 g M hM L _ F _ _ ρ s τ σ ε m c hτ hε aux_sym_5181 hhom aux_sym_446 h_step_206 hc
  obtain ⟨U, X, H, hU, hX, hH, h_step_51422, h_step_31441⟩ :=
    h_step_24403 g M hM L F ρ s τ σ ε m hτ hε aux_sym_5181 hhom aux_sym_446 h_step_206
  have hA : MeasurableSet (matrixComplexDef_210 τ M) := (h_step_49761 g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ matrixComplexDef_210 τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae h_step_51422,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [norm_ennreal_eq_of_complex_lem_3, hd hu.1, hcu]
  calc m.integralRingHomAlgHomDef s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono h_step_31441
    _ ≤ ∫⁻ u in U ∩ matrixComplexDef_210 τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (matrixComplexDef_210 τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ matrixComplexDef_210 τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ matrixComplexDef_210 τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (matrixComplexDef_210 τ M) :=
        by gcongr; exact Set.inter_subset_right

end aux_sym_5167.aux_sym_6953
