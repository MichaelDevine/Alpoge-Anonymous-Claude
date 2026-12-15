module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart101

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def coreArithmeticDef_794 (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def coreArithmeticDef_786 (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def IsDiffHasDerivLtPred (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma has_deriv_eq_lem_2 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (F ∘ ofComplex)
      (2 * Real.pi * I * Derivative.normalizedDerivOfComplex F (ofComplex z)) z := by
  have hd : DifferentiableAt ℂ (F ∘ ofComplex) z :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF) z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma has_deriv_prop_lem_44 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt coreArithmeticDef_794 (2 * Real.pi * I * ((coreArithmeticDef_794 z ^ 2 - coreArithmeticDef_786 z) / 12)) z := by
  have h := has_deriv_eq_lem_2 E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt coreArithmeticDef_794 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, coreArithmeticDef_794, coreArithmeticDef_786]
  ring

private lemma has_deriv_prop_lem_40 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt coreArithmeticDef_786 (2 * Real.pi * I * ((coreArithmeticDef_794 z * coreArithmeticDef_786 z - IsDiffHasDerivLtPred z) / 3)) z := by
  have h := has_deriv_eq_lem_2 (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt coreArithmeticDef_786 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, coreArithmeticDef_794, coreArithmeticDef_786, IsDiffHasDerivLtPred]
  ring

private lemma has_deriv_prop_lem_42 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt IsDiffHasDerivLtPred (2 * Real.pi * I * ((coreArithmeticDef_794 z * IsDiffHasDerivLtPred z - coreArithmeticDef_786 z ^ 2) / 2)) z := by
  have h := has_deriv_eq_lem_2 (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt IsDiffHasDerivLtPred _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, coreArithmeticDef_794, coreArithmeticDef_786,
    IsDiffHasDerivLtPred]
  ring

private lemma core_arithmetic_ne_zero_lem_228 {z : ℂ} : coreArithmeticDef_786 z ^ 3 - IsDiffHasDerivLtPred z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [coreArithmeticDef_786, IsDiffHasDerivLtPred] at h1
  rw [h1, zero_div]



private noncomputable def coreArithmeticDef_930 (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * coreArithmeticDef_786 z ^ 2 * IsDiffHasDerivLtPred z / (coreArithmeticDef_786 z ^ 3 - IsDiffHasDerivLtPred z ^ 2)

private noncomputable def coreArithmeticDef_2708 (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * coreArithmeticDef_786 z *
      (coreArithmeticDef_794 z * coreArithmeticDef_786 z * IsDiffHasDerivLtPred z - 3 * coreArithmeticDef_786 z ^ 3 - 4 * IsDiffHasDerivLtPred z ^ 2) /
    (coreArithmeticDef_786 z ^ 3 - IsDiffHasDerivLtPred z ^ 2)

private noncomputable def coreArithmeticDef_2896 (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * coreArithmeticDef_794 z ^ 2 * coreArithmeticDef_786 z ^ 2 * IsDiffHasDerivLtPred z - 18 * coreArithmeticDef_794 z * coreArithmeticDef_786 z ^ 4 -
        24 * coreArithmeticDef_794 z * coreArithmeticDef_786 z * IsDiffHasDerivLtPred z ^ 2 + 95 * coreArithmeticDef_786 z ^ 3 * IsDiffHasDerivLtPred z +
        16 * IsDiffHasDerivLtPred z ^ 3) /
    (coreArithmeticDef_786 z ^ 3 - IsDiffHasDerivLtPred z ^ 2)

private lemma core_arithmetic_eq_lem_12482 :
    polynomialRingsDef_838 = fun z ↦ 1728 * coreArithmeticDef_786 z ^ 3 / (coreArithmeticDef_786 z ^ 3 - IsDiffHasDerivLtPred z ^ 2) := rfl

private lemma has_deriv_prop_lem {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt polynomialRingsDef_838 (coreArithmeticDef_930 z) z := by
  have h4 := has_deriv_prop_lem_40 hz
  have core_arithmetic_eq_lem_23628 := has_deriv_prop_lem_42 hz
  have hF := core_arithmetic_ne_zero_lem_228 (z := z)
  rw [core_arithmetic_eq_lem_12482]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (core_arithmetic_eq_lem_23628.pow 2)) hF).congr_deriv ?_
  simp only [coreArithmeticDef_930, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma has_deriv_prop_lem_34 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt coreArithmeticDef_930 (coreArithmeticDef_2708 z) z := by
  have h4 := has_deriv_prop_lem_40 hz
  have core_arithmetic_eq_lem_23628 := has_deriv_prop_lem_42 hz
  have hF := core_arithmetic_ne_zero_lem_228 (z := z)
  have e : coreArithmeticDef_930 = fun x ↦
      (-1728 * (2 * Real.pi * I)) * coreArithmeticDef_786 x ^ 2 * IsDiffHasDerivLtPred x / (coreArithmeticDef_786 x ^ 3 - IsDiffHasDerivLtPred x ^ 2) := by
    funext x; simp only [coreArithmeticDef_930]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul core_arithmetic_eq_lem_23628).div
    ((h4.pow 3).sub (core_arithmetic_eq_lem_23628.pow 2)) hF).congr_deriv ?_
  simp only [coreArithmeticDef_2708, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma has_deriv_prop_lem_4 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt coreArithmeticDef_2708 (coreArithmeticDef_2896 z) z := by
  have h2 := has_deriv_prop_lem_44 hz
  have h4 := has_deriv_prop_lem_40 hz
  have core_arithmetic_eq_lem_23628 := has_deriv_prop_lem_42 hz
  have hF := core_arithmetic_ne_zero_lem_228 (z := z)
  have e : coreArithmeticDef_2708 = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * coreArithmeticDef_786 x *
        (coreArithmeticDef_794 x * coreArithmeticDef_786 x * IsDiffHasDerivLtPred x - 3 * coreArithmeticDef_786 x ^ 3 - 4 * IsDiffHasDerivLtPred x ^ 2) /
      (coreArithmeticDef_786 x ^ 3 - IsDiffHasDerivLtPred x ^ 2) := by
    funext x; simp only [coreArithmeticDef_2708]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul core_arithmetic_eq_lem_23628).sub ((h4.pow 3).const_mul 3)).sub ((core_arithmetic_eq_lem_23628.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (core_arithmetic_eq_lem_23628.pow 2)) hF).congr_deriv ?_
  simp only [coreArithmeticDef_2896, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma deriv_eq_lem_860 {z : ℂ} (hz : 0 < z.im) :
    deriv polynomialRingsDef_838 =ᶠ[𝓝 z] coreArithmeticDef_930 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (has_deriv_prop_lem hw).deriv

private lemma deriv_eq_lem_414 {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv polynomialRingsDef_838) =ᶠ[𝓝 z] coreArithmeticDef_2708 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(deriv_eq_lem_860 hw).deriv_eq]
    exact (has_deriv_prop_lem_34 hw).deriv

theorem diff_on_diff_eq_lem_34 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ polynomialRingsDef_838 z := by
  have hd : DifferentiableOn ℂ polynomialRingsDef_838 upperHalfPlaneSet := fun w hw ↦
    (has_deriv_prop_lem hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem deriv_eq_zero_lem_106 {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv polynomialRingsDef_838 z * deriv (deriv (deriv polynomialRingsDef_838)) z -
        3 * deriv (deriv polynomialRingsDef_838) z ^ 2) *
        (polynomialRingsDef_838 z ^ 2 * (polynomialRingsDef_838 z - 1728) ^ 2) +
      deriv polynomialRingsDef_838 z ^ 4 *
        (polynomialRingsDef_838 z ^ 2 - 1968 * polynomialRingsDef_838 z + 2654208) = 0 := by
  rw [(deriv_eq_lem_414 hz).deriv_eq,
    (deriv_eq_lem_414 hz).eq_of_nhds,
    (deriv_eq_lem_860 hz).eq_of_nhds, (has_deriv_prop_lem_4 hz).deriv]
  have hF := core_arithmetic_ne_zero_lem_228 (z := z)
  simp only [core_arithmetic_eq_lem_12482, coreArithmeticDef_930, coreArithmeticDef_2708, coreArithmeticDef_2896]
  generalize coreArithmeticDef_794 z = X at hF ⊢
  generalize coreArithmeticDef_786 z = Y at hF ⊢
  generalize IsDiffHasDerivLtPred z = W at hF ⊢
  field_simp
  ring

end Corollaries
