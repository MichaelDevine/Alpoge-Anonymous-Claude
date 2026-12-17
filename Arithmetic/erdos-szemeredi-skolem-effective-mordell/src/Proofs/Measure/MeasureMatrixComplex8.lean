module
public import Proofs.Measure.MeasurableMeasureIntegral17
import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory Matrix

private def matrixComplexDef_40 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (aux_sym_9366 : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (aux_sym_9366.1 j : ℂ)) + τ *ᵥ fun j => (aux_sym_9366.2 j : ℂ)

private theorem continuous_of_matrix_complex_lem_3 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (matrixComplexDef_40 τ) := by
  unfold matrixComplexDef_40
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem subset_of_matrix_complex_lem {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    matrixComplexDef_210 τ r ⊆ matrixComplexDef_40 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem aux_lem_21507 : measurableMeasureMatrixDef_2 := by
  intro g τ r hτ
  refine ⟨MeasurableMeasureNs59.measurable_of_matrix_complex_lem hτ r, ?_⟩
  have hK : IsCompact (matrixComplexDef_40 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_of_matrix_complex_lem_3 τ)
  exact (measure_mono (subset_of_matrix_complex_lem τ r)).trans_lt hK.measure_lt_top

end aux_sym_5167.aux_sym_6953
