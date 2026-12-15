import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1762

open Arithmetic2.Hyperbolic

variable {n : ℕ}

theorem exp_integral_eq_lem_14 {φ : Space2 n → ℝ} {A G : Space2 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_step_hyp_34548 : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : Space2 n) :
    ∫ y, (derivDef_8 A y u - derivDef_8 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (derivDef_32 G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : Space2 n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : Space2 n → ℂ := fun y => A y * W y with hF
  set g : Space2 n → ℂ := fun y => conjCLE (G y) with hg
  have h_diff_hyp_44 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have h_step_hyp_24238 : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((h_diff_hyp_44 y).neg.exp)
  have h_step_hyp_20170 : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have h_eq_hyp_198 : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (h_step_hyp_20170 y).mul (h_step_hyp_24238 y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (h_diff_hyp_44 y)
    rw [h.fderiv]; rfl
  have h_eq_hyp_4166 : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(h_eq_hyp_198 y).fderiv]; simp [hW]; ring
  have matrix_linear_eq_lem_5466 : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have h_nat_deg_eq_hyp : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have h_diff_hyp_104 : ContDiff ℝ ∞ F := hA.mul h_nat_deg_eq_hyp
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := h_step_hyp_34548.mul_right
  have h_cont_hyp_14 : Continuous (fderiv ℝ F) := h_diff_hyp_104.continuous_fderiv (by simp)
  have h_cont_hyp_68 : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have h_deriv_integral_hyp : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((h_cont_hyp_14.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((h_diff_hyp_104.continuous.mul (h_cont_hyp_68.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((h_diff_hyp_104.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (h_eq_hyp_198 x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (derivDef_8 A y u - derivDef_8 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [derivDef_8, hφc, h_eq_hyp_4166, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (derivDef_32 G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [derivDef_32, matrix_linear_eq_lem_5466, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have core_arithmetic_le_lem_4728 : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((h_cont_hyp_14.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have core_arithmetic_le_lem_2850 : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (h_diff_hyp_104.continuous.mul (h_cont_hyp_68.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (core_arithmetic_le_lem_4728 u) ((core_arithmetic_le_lem_4728 _).const_mul I),
    integral_sub (core_arithmetic_le_lem_2850 u) ((core_arithmetic_le_lem_2850 _).const_mul I), integral_const_mul, integral_const_mul, h_deriv_integral_hyp, h_deriv_integral_hyp]
  ring

end Arithmetic2.Hyperbolic.ConvexMeasureNs1762
