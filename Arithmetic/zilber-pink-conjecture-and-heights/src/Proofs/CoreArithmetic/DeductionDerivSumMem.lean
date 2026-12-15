import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction
namespace Core
namespace CoreArithmeticNs140

open Complex Filter Topology Metric

theorem deriv_sum_mem_of_diff_prod_lem (F g : ℂ → ℂ) (hF : Differentiable ℂ F) (hg : Differentiable ℂ g)
    (Z : Finset ℂ) (n : ℂ → ℕ) (hfac : ∀ z : ℂ, F z = (∏ ρ ∈ Z, (z - ρ) ^ n ρ) * g z) (s : ℂ)
    (hs : F s ≠ 0) :
    deriv (logDeriv g) s = deriv (logDeriv F) s + ∑ ρ ∈ Z, (n ρ : ℂ) / (s - ρ) ^ 2 := by
  have h_norm_lt_hyp_86 : F = (fun z => ∏ ρ ∈ Z, (z - ρ) ^ n ρ) * g := funext hfac
  have key : ∀ z, F z ≠ 0 →
      logDeriv F z = (∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ)) + logDeriv g z := by
    intro z hz
    rw [hfac z] at hz
    have hP : (∏ ρ ∈ Z, (z - ρ) ^ n ρ) ≠ 0 := left_ne_zero_of_mul hz
    have h_ne_zero_hyp_186 : g z ≠ 0 := right_ne_zero_of_mul hz
    have h_dvd_hyp_16 : ∀ ρ ∈ Z, (z - ρ) ^ n ρ ≠ 0 := Finset.prod_ne_zero_iff.mp hP
    rw [h_norm_lt_hyp_86, logDeriv_mul (f := fun z => ∏ ρ ∈ Z, (z - ρ) ^ n ρ) z hP h_ne_zero_hyp_186 (by fun_prop) (hg z),
      logDeriv_fun_prod (f := fun ρ z => (z - ρ) ^ n ρ) h_dvd_hyp_16 (fun ρ _ => by fun_prop)]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [logDeriv_fun_pow (f := fun z => z - ρ) (by fun_prop), logDeriv_apply]
    simp [div_eq_mul_inv]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in 𝓝 s, F z ≠ 0 := hF.continuous.continuousAt.eventually_ne hs
  have heq : logDeriv F =ᶠ[𝓝 s] fun z => (∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ)) + logDeriv g z :=
    matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun z hz => key z hz
  have hgs : g s ≠ 0 := by
    intro h0
    exact hs (by rw [hfac s, h0, mul_zero])
  have h_abs_hyp_36 : ∀ ρ ∈ Z, HasDerivAt (fun z => (n ρ : ℂ) / (z - ρ))
      (-((n ρ : ℂ) / (s - ρ) ^ 2)) s := by
    intro ρ hρ
    by_cases hn : n ρ = 0
    · simp only [hn, Nat.cast_zero, zero_div, neg_zero]
      exact hasDerivAt_const s (0 : ℂ)
    · have h_lt_hyp_108 : s - ρ ≠ 0 := by
        intro h0
        apply hs
        rw [hfac s, Finset.prod_eq_zero hρ (by rw [h0, zero_pow hn]), zero_mul]
      have h1 : HasDerivAt (fun z => (n ρ : ℂ) / (z - ρ))
          ((0 * (s - ρ) - (n ρ : ℂ) * 1) / (s - ρ) ^ 2) s :=
        (hasDerivAt_const s (n ρ : ℂ)).div ((hasDerivAt_id' s).sub_const ρ) h_lt_hyp_108
      convert h1 using 1
      ring
  have hsum := HasDerivAt.fun_sum h_abs_hyp_36
  have hlg : DifferentiableAt ℂ (logDeriv g) s := by
    have hd : DifferentiableAt ℂ (deriv g) s := (hg.analyticAt s).deriv.differentiableAt
    exact hd.div (hg s) hgs
  have h2 : HasDerivAt (fun z => (∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ)) + logDeriv g z)
      ((∑ ρ ∈ Z, -((n ρ : ℂ) / (s - ρ) ^ 2)) + deriv (logDeriv g) s) s :=
    hsum.add hlg.hasDerivAt
  rw [heq.deriv_eq, h2.deriv, Finset.sum_neg_distrib]
  ring

end CoreArithmeticNs140
end Core
end Deduction
