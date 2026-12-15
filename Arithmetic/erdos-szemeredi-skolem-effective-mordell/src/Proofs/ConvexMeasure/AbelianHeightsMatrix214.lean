module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory Matrix

private def matrixDef_214 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (polynomialRingsDef_1072 : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (polynomialRingsDef_1072.1 j : ℂ)) + τ *ᵥ fun j => (polynomialRingsDef_1072.2 j : ℂ)

private theorem cont_prop_of_matrix_lem_2 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (matrixDef_214 τ) := by
  unfold matrixDef_214
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem convex_measure_subset_of_matrix_lem {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    IsMatrixAbsMatrixExistsPred2 τ r ⊆ matrixDef_214 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem compact_eq_lem_4 : IsMeasurableMatrixLtPred := by
  intro g τ r hτ
  refine ⟨MatrixLinearAnalyticNs.measurable_prop_of_matrix_lem hτ r, ?_⟩
  have hK : IsCompact (matrixDef_214 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (cont_prop_of_matrix_lem_2 τ)
  exact (measure_mono (convex_measure_subset_of_matrix_lem τ r)).trans_lt hK.measure_lt_top

end Arithmetic2.AbelianHeights
