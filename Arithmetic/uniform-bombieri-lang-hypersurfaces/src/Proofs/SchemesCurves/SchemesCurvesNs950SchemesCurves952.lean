module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs950
open Arithmetic2.CompleteVarieties Arithmetic2.V.SchemeSetting

theorem schemes_curves_prop_lem_952 (hFE : InjStruct16) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank deriv_sum_eq_of_coeff_lem
  have hτ : (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (τ i)).det = 1 := by
    have matrix_linear_le_lem_796 : (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (τ i)) = 1 := by
      ext i j
      simp [diff_deriv_eq_lem_12, Matrix.one_apply]
    rw [matrix_linear_le_lem_796, Matrix.det_one]
  have h_exp_le_hyp_114 := congrArg E h
  simp only [map_smul, smul_eq_mul] at h_exp_le_hyp_114
  rw [hE τ, hE y, hτ, mul_one] at h_exp_le_hyp_114
  simpa [matrix_linear_eq_lem_128, mul_assoc] using h_exp_le_hyp_114

end Arithmetic2.CompleteVarieties.SchemesCurvesNs950
