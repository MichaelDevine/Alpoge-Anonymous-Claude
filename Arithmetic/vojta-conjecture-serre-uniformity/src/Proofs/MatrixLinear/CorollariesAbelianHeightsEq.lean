module
public import Proofs.MatrixLinear.CorollariesMatrixLinear820

@[expose] public section

namespace Corollaries

open UpperHalfPlane

theorem abelian_heights_eq_lem_2346 {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem matrix_linear_ne_zero_lem_248 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem matrix_ne_zero_lem_36 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem matrix_linear_ne_zero_lem_852 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro core_arithmetic_eq_of_has_deriv_lem
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := matrix_linear_ne_zero_lem_248 L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [core_arithmetic_eq_of_has_deriv_lem]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem matrix_linear_exists_lem_754 (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (matrixLinearDef_820 τ μ hμ).lattice := by
  have h1 := matrix_linear_ne_zero_lem_248 L
  have h2 := matrix_ne_zero_lem_36 L
  rcases lt_or_gt_of_ne (matrix_linear_ne_zero_lem_852 L) with core_arithmetic_eq_of_has_deriv_lem | core_arithmetic_eq_of_has_deriv_lem
  · have h_cont_hyp_250 : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos core_arithmetic_eq_of_has_deriv_lem (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) h_cont_hyp_250, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, matrixLinearDef_820, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) core_arithmetic_eq_of_has_deriv_lem, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, matrixLinearDef_820, mul_div_cancel₀ _ h1]

end Corollaries
