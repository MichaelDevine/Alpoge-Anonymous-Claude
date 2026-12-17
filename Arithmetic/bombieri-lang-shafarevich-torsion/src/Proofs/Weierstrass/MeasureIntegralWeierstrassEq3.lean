module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open MeasureTheory

private lemma eq_of_weierstrass_lem_25 (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) (x : ℂ) :
    aux_sym_6085 (C • W) x = (↑C.u⁻¹ : ℂ) ^ 6 * aux_sym_6085 W ((C.u : ℂ) ^ 2 * x + C.r) := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  simp only [aux_sym_6085, WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma integral_norm_eq_of_complex_lem_2 (f : ℂ → ℝ) {c : ℂ} (hc : c ≠ 0) (r : ℂ) :
    ∫ x, f (c * x + r) = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
  have aux_sym_6395 : LinearMap.det (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
    rw [show (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = (LinearMap.mulLeft ℂ c).restrictScalars ℝ
      from rfl, LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖c‖ ^ 2 := by positivity
  have aux_sym_5060 : Measure.map (fun x : ℂ => c * x) volume =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
      (f := LinearMap.mulLeft ℝ c) (by rw [aux_sym_6395]; exact hpos.ne')
    rw [aux_sym_6395, abs_of_pos (inv_pos.2 hpos)] at h
    exact h
  calc ∫ x, f (c * x + r) = ∫ x, (fun y => f (y + r)) (c * x) := rfl
    _ = ∫ y, f (y + r) ∂(Measure.map (fun x : ℂ => c * x) volume) :=
      (MeasurableEmbedding.integral_map (f := fun x : ℂ => c * x)
        (Homeomorph.mulLeft₀ c hc).measurableEmbedding (fun y => f (y + r))).symm
    _ = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
      rw [aux_sym_5060, integral_smul_measure, integral_add_right_eq_self,
        ENNReal.toReal_ofReal (inv_pos.2 hpos).le, smul_eq_mul]

private lemma complex_norm_eq_of_weierstrass_lem_3 (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) :
    curveArea_2 (C • W) = ‖(C.u : ℂ)‖ ^ 2 * curveArea_2 W := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  have h_step_55675 : (fun x => ‖aux_sym_6085 (C • W) x‖⁻¹) =
      fun x => ‖(C.u : ℂ)‖ ^ 6 * (fun y => ‖aux_sym_6085 W y‖⁻¹) ((C.u : ℂ) ^ 2 * x + C.r) := by
    funext x
    rw [eq_of_weierstrass_lem_25, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv,
      mul_inv, inv_pow, inv_inv]
  unfold curveArea_2
  rw [h_step_55675, integral_const_mul,
    integral_norm_eq_of_complex_lem_2 (fun y => ‖aux_sym_6085 W y‖⁻¹) (pow_ne_zero 2 hu) C.r,
    norm_pow]
  field_simp

theorem aux_lem_16014 : weierstrassComplexNormDef_5 := by
  intro W C
  rw [complex_norm_eq_of_weierstrass_lem_3, WeierstrassCurve.variableChange_Δ, norm_mul, norm_pow,
    Units.val_inv_eq_inv_val, norm_inv]
  field_simp

end AuxNs3019
