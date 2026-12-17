module
public import Proofs.General.AuxModule139

@[expose] public section

namespace AuxNs3019

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def complexDef_166 (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def aux_sym_2984 (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def aux_sym_9245 (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma deriv_of_complex_lem_3 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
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

private lemma deriv_of_complex_lem_51 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt complexDef_166 (2 * Real.pi * I * ((complexDef_166 z ^ 2 - aux_sym_2984 z) / 12)) z := by
  have h := deriv_of_complex_lem_3 E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt complexDef_166 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, complexDef_166, aux_sym_2984]
  ring

private lemma deriv_of_complex_lem_44 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt aux_sym_2984 (2 * Real.pi * I * ((complexDef_166 z * aux_sym_2984 z - aux_sym_9245 z) / 3)) z := by
  have h := deriv_of_complex_lem_3 (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt aux_sym_2984 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, complexDef_166, aux_sym_2984, aux_sym_9245]
  ring

private lemma deriv_of_complex_lem_45 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt aux_sym_9245 (2 * Real.pi * I * ((complexDef_166 z * aux_sym_9245 z - aux_sym_2984 z ^ 2) / 2)) z := by
  have h := deriv_of_complex_lem_3 (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt aux_sym_9245 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, complexDef_166, aux_sym_2984,
    aux_sym_9245]
  ring

private lemma ne_zero_of_complex_lem_19 {z : ℂ} : aux_sym_2984 z ^ 3 - aux_sym_9245 z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [aux_sym_2984, aux_sym_9245] at h1
  rw [h1, zero_div]



private noncomputable def complexDef_189 (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * aux_sym_2984 z ^ 2 * aux_sym_9245 z / (aux_sym_2984 z ^ 3 - aux_sym_9245 z ^ 2)

private noncomputable def complexDef_603 (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * aux_sym_2984 z *
      (complexDef_166 z * aux_sym_2984 z * aux_sym_9245 z - 3 * aux_sym_2984 z ^ 3 - 4 * aux_sym_9245 z ^ 2) /
    (aux_sym_2984 z ^ 3 - aux_sym_9245 z ^ 2)

private noncomputable def complexDef_644 (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * complexDef_166 z ^ 2 * aux_sym_2984 z ^ 2 * aux_sym_9245 z - 18 * complexDef_166 z * aux_sym_2984 z ^ 4 -
        24 * complexDef_166 z * aux_sym_2984 z * aux_sym_9245 z ^ 2 + 95 * aux_sym_2984 z ^ 3 * aux_sym_9245 z +
        16 * aux_sym_9245 z ^ 3) /
    (aux_sym_2984 z ^ 3 - aux_sym_9245 z ^ 2)

private lemma aux_eq_lem_8062 :
    aux_sym_7319 = fun z ↦ 1728 * aux_sym_2984 z ^ 3 / (aux_sym_2984 z ^ 3 - aux_sym_9245 z ^ 2) := rfl

private lemma deriv_of_complex_lem_2 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt aux_sym_7319 (complexDef_189 z) z := by
  have h4 := deriv_of_complex_lem_44 hz
  have aux_sym_10106 := deriv_of_complex_lem_45 hz
  have hF := ne_zero_of_complex_lem_19 (z := z)
  rw [aux_eq_lem_8062]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (aux_sym_10106.pow 2)) hF).congr_deriv ?_
  simp only [complexDef_189, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma deriv_of_complex_lem_38 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt complexDef_189 (complexDef_603 z) z := by
  have h4 := deriv_of_complex_lem_44 hz
  have aux_sym_10106 := deriv_of_complex_lem_45 hz
  have hF := ne_zero_of_complex_lem_19 (z := z)
  have e : complexDef_189 = fun x ↦
      (-1728 * (2 * Real.pi * I)) * aux_sym_2984 x ^ 2 * aux_sym_9245 x / (aux_sym_2984 x ^ 3 - aux_sym_9245 x ^ 2) := by
    funext x; simp only [complexDef_189]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul aux_sym_10106).div
    ((h4.pow 3).sub (aux_sym_10106.pow 2)) hF).congr_deriv ?_
  simp only [complexDef_603, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma deriv_of_complex_lem_9 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt complexDef_603 (complexDef_644 z) z := by
  have h2 := deriv_of_complex_lem_51 hz
  have h4 := deriv_of_complex_lem_44 hz
  have aux_sym_10106 := deriv_of_complex_lem_45 hz
  have hF := ne_zero_of_complex_lem_19 (z := z)
  have e : complexDef_603 = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * aux_sym_2984 x *
        (complexDef_166 x * aux_sym_2984 x * aux_sym_9245 x - 3 * aux_sym_2984 x ^ 3 - 4 * aux_sym_9245 x ^ 2) /
      (aux_sym_2984 x ^ 3 - aux_sym_9245 x ^ 2) := by
    funext x; simp only [complexDef_603]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul aux_sym_10106).sub ((h4.pow 3).const_mul 3)).sub ((aux_sym_10106.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (aux_sym_10106.pow 2)) hF).congr_deriv ?_
  simp only [complexDef_644, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma deriv_nhds_of_complex_lem_4 {z : ℂ} (hz : 0 < z.im) :
    deriv aux_sym_7319 =ᶠ[𝓝 z] complexDef_189 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (deriv_of_complex_lem_2 hw).deriv

private lemma deriv_nhds_of_complex_lem_2 {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv aux_sym_7319) =ᶠ[𝓝 z] complexDef_603 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(deriv_nhds_of_complex_lem_4 hw).deriv_eq]
    exact (deriv_of_complex_lem_38 hw).deriv

theorem aux_sym_7401 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ aux_sym_7319 z := by
  have hd : DifferentiableOn ℂ aux_sym_7319 upperHalfPlaneSet := fun w hw ↦
    (deriv_of_complex_lem_2 hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem deriv_eq_zero_of_complex_lem_2 {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv aux_sym_7319 z * deriv (deriv (deriv aux_sym_7319)) z -
        3 * deriv (deriv aux_sym_7319) z ^ 2) *
        (aux_sym_7319 z ^ 2 * (aux_sym_7319 z - 1728) ^ 2) +
      deriv aux_sym_7319 z ^ 4 *
        (aux_sym_7319 z ^ 2 - 1968 * aux_sym_7319 z + 2654208) = 0 := by
  rw [(deriv_nhds_of_complex_lem_2 hz).deriv_eq,
    (deriv_nhds_of_complex_lem_2 hz).eq_of_nhds,
    (deriv_nhds_of_complex_lem_4 hz).eq_of_nhds, (deriv_of_complex_lem_9 hz).deriv]
  have hF := ne_zero_of_complex_lem_19 (z := z)
  simp only [aux_eq_lem_8062, complexDef_189, complexDef_603, complexDef_644]
  generalize complexDef_166 z = X at hF ⊢
  generalize aux_sym_2984 z = Y at hF ⊢
  generalize aux_sym_9245 z = W at hF ⊢
  field_simp
  ring

end AuxNs3019
