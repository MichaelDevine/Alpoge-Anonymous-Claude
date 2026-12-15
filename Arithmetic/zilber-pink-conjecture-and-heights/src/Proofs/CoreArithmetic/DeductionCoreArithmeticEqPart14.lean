import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58

namespace Deduction
namespace Core
namespace ZetaLSeriesNs40

open Complex Filter Topology Metric

theorem core_arithmetic_eq_zero_of_diff_lem (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (hsym : GaloisCardValStruct P) (t : ℝ) (ht : P ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) :
    (logDeriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re = 0 := by
  set g : ℝ → ℂ := fun σ => P ((σ : ℂ) + (t : ℂ) * I) with h_step_hyp_44526
  have hg : ∀ σ : ℝ, HasDerivAt g (deriv P ((σ : ℂ) + (t : ℂ) * I)) σ := by
    intro σ
    have h1 : HasDerivAt (fun z : ℂ => P (z + (t : ℂ) * I)) (deriv P ((σ : ℂ) + (t : ℂ) * I))
        (σ : ℂ) := (hP _).hasDerivAt.comp_add_const (σ : ℂ) ((t : ℂ) * I)
    exact h1.comp_ofReal
  set φ : ℝ → ℝ := fun σ => ‖g σ‖ ^ 2 with h_step_hyp_44674
  have hφ : ∀ σ : ℝ, HasDerivAt φ (2 * inner ℝ (g σ) (deriv P ((σ : ℂ) + (t : ℂ) * I))) σ :=
    fun σ => (hg σ).norm_sq
  have h_eq_hyp_6322 : (fun σ : ℝ => φ (1 - σ)) = φ := by
    funext σ
    simp only [h_step_hyp_44674, h_step_hyp_44526]
    have e : ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I = 1 - (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, hsym]
  have hA := (hφ (1 - 1 / 2)).comp_const_sub (1 : ℝ) (1 / 2)
  rw [h_eq_hyp_6322] at hA
  have hB := hφ (1 / 2)
  have huniq := hA.unique hB
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e2] at huniq
  have witt_subspace_eq_zero_lem_174 : inner ℝ (g (1 / 2)) (deriv P (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
    linarith
  have hs : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  simp only [h_step_hyp_44526, hs] at witt_subspace_eq_zero_lem_174
  rw [Complex.inner] at witt_subspace_eq_zero_lem_174
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at witt_subspace_eq_zero_lem_174
  rw [logDeriv_apply, Complex.div_re, ← add_div]
  have hnum : (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).re +
      (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).im * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).im = 0 := by
    linarith
  rw [hnum, zero_div]

end ZetaLSeriesNs40
end Core
end Deduction
