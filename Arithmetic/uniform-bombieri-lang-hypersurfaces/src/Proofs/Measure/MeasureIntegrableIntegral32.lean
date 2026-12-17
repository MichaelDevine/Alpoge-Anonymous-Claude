import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs41

open aux_sym_5167.AuxNs5459

variable {n : ℕ}

theorem integral_complex_lem_19 {φ : AuxStruct22 n → ℝ} {A G : AuxStruct22 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_step_30459 : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : AuxStruct22 n) :
    ∫ y, (aux_sym_310 A y u - aux_sym_310 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (aux_sym_1609 G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : AuxStruct22 n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : AuxStruct22 n → ℂ := fun y => A y * W y with hF
  set g : AuxStruct22 n → ℂ := fun y => conjCLE (G y) with hg
  have h_step_20666 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have h_step_21476 : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((h_step_20666 y).neg.exp)
  have h_step_17840 : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have h_step_1316 : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (h_step_17840 y).mul (h_step_21476 y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (h_step_20666 y)
    rw [h.fderiv]; rfl
  have h_step_23571 : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(h_step_1316 y).fderiv]; simp [hW]; ring
  have aux_sym_4448 : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have h_step_2235 : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have h_step_55963 : ContDiff ℝ ∞ F := hA.mul h_step_2235
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := h_step_30459.mul_right
  have h_step_2723 : Continuous (fderiv ℝ F) := h_step_55963.continuous_fderiv (by simp)
  have h_step_11930 : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have h_step_28274 : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((h_step_2723.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((h_step_55963.continuous.mul (h_step_11930.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((h_step_55963.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (h_step_1316 x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (aux_sym_310 A y u - aux_sym_310 (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [aux_sym_310, hφc, h_step_23571, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (aux_sym_1609 G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [aux_sym_1609, aux_sym_4448, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have aux_sym_7635 : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((h_step_2723.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have aux_sym_4725 : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (h_step_55963.continuous.mul (h_step_11930.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (aux_sym_7635 u) ((aux_sym_7635 _).const_mul I),
    integral_sub (aux_sym_4725 u) ((aux_sym_4725 _).const_mul I), integral_const_mul, integral_const_mul, h_step_28274, h_step_28274]
  ring

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs41
