import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma matrix_eq_lem_838 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma core_arithmetic_eq_zero_of_deriv_lem_2 {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → complexAnalyticDef_90 g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    convexMeasureDef_96 ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : complexAnalyticDef_106 g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [convexMeasureDef_96, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [convexMeasureDef_96, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem core_arithmetic_eq_lem_19600 : IsComplexAnalyticEqPred262 := by
  intro hU g d _ artinGaloisDef_1108 σ w z hgm hσ hB diff_det_eq_of_matrix_lem_6 hz
  set G := artinGaloisDef_1108 w with hG
  set S := sym (σ w) with hS
  set derivSumDef_2 := convexMeasureDef_96 ℂ artinGaloisDef_1108 w z with h_le_hyp_6002
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have h_step_hyp_48296 : IsAnalyticMatrixMatrixEqPred ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : complexAnalyticDef_106 g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have h_step_hyp_44356 : IsAnalyticMatrixMatrixEqPred ℂ (fun y => (artinGaloisDef_1108 y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have mvpoly_poly_tot_deg_le_lem_206 := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ h_step_hyp_48296 h_step_hyp_44356).2 w rfl z
  have h_step_hyp_38314 : derivSumDef_2.toBlocks₁₂ = S * derivSumDef_2.toBlocks₂₂ := by
    have h_integral_hyp_50 : convexMeasureDef_96 ℂ (fun y => (artinGaloisDef_1108 y).toBlocks₁₂) w z =
        convexMeasureDef_96 ℂ (fun y => sym (σ y) * (artinGaloisDef_1108 y).toBlocks₂₂) w z := by
      ext i j
      simp only [convexMeasureDef_96, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [mvpoly_poly_tot_deg_le_lem_206, core_arithmetic_eq_zero_of_deriv_lem_2 hσ hz, Matrix.zero_mul, zero_add] at h_integral_hyp_50
    have h12 : derivSumDef_2.toBlocks₁₂ = convexMeasureDef_96 ℂ (fun y => (artinGaloisDef_1108 y).toBlocks₁₂) w z := by ext i j; rfl
    have h_step_hyp_13280 : derivSumDef_2.toBlocks₂₂ = convexMeasureDef_96 ℂ (fun y => (artinGaloisDef_1108 y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, h_step_hyp_13280, h_integral_hyp_50]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6
  have hcol : G⁻¹ * fromRows S (1 : ArtinGaloisNs1088 g) * G.toBlocks₂₂ = fromRows (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) := by
    have artin_galois_le_lem_3434 : fromRows S (1 : ArtinGaloisNs1088 g) * G.toBlocks₂₂ = G * fromRows (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) := by
      rw [matrix_eq_lem_838, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, artin_galois_le_lem_3434, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) * G⁻¹ * fromRows S (1 : ArtinGaloisNs1088 g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) * G⁻¹ * fromRows S (1 : ArtinGaloisNs1088 g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have h_step_hyp_14332 : ev S (derivSumDef_2 * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      matrix_eq_lem_838, fromCols_mul_fromRows, h_step_hyp_38314]
    simp
  calc ev S (derivSumDef_2 * G⁻¹) = ev S (derivSumDef_2 * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) * G⁻¹ * fromRows S (1 : ArtinGaloisNs1088 g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h_step_hyp_14332, Matrix.zero_mul]

end MatrixLinearNs2372.MatrixLinearNs1428
