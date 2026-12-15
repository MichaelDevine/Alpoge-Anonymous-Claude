module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem matrix_linear_prop_lem_276 (hR : SchemesCurvesNs884) (hD : AbelianHeightsStruct226) (hE : InjStruct16) {k : Type}
    [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} (K : V.SchemesCurvesNs8) (hK : K.WittSubspaceNs614) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := hD k V τ hτ
  obtain ⟨E, h_step_hyp_61088, h_lt_hyp_2190⟩ := hE k V.K V.dim (hR k V) deriv_sum_eq_of_coeff_lem
  have h1 : E (finrankSubmoduleMatrixDef τ) = 1 := by
    have hm : (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (τ i)) = 1 := by
      ext i j
      simp [diff_deriv_eq_lem_12, Matrix.one_apply]
    rw [finrankSubmoduleMatrixDef, h_step_hyp_61088, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have h_step_hyp_25444 : ω = E ω • finrankSubmoduleMatrixDef τ := by
    apply h_lt_hyp_2190
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← h_step_hyp_25444]

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
