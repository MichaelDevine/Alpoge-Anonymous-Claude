module
public import Proofs.Calculus.ComplexDerivEventually12

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma complex_analytic_lem_59 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma complex_analytic_lem_58 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma complex_analytic_lem_146 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma eq_of_complex_analytic_lem_13 {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem aux_lem_11461 : complexDef_539 := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have h_step_55331 := (complex_analytic_lem_146 τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    h_step_55331.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have aux_sym_4384 : ModularForm.E₄ τ₀ = 0 := by
      simpa [aux_sym_10519, hΔ] using h0
    have h_step_53591 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro aux_sym_10106
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, aux_sym_4384, aux_sym_10106]
      ring
    have h_step_55675 : (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, aux_sym_10519, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := eq_of_complex_analytic_lem_13 (complex_analytic_lem_59 τ₀) (complex_deriv_lem_211 aux_sym_4384)
        (by simp [h_step_53591, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, aux_sym_4384] using this
    rw [h_step_55675, analyticOrderAt_mul ((complex_analytic_lem_59 τ₀).pow 3) h_step_55331,
      analyticOrderAt_pow (complex_analytic_lem_59 τ₀), h4, hinv]
    norm_num
  · have aux_sym_4384 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [aux_sym_10519, h])
    have h_step_53591 : ModularForm.E₆ τ₀ = 0 := by
      have h := aux_eq_lem_9113 τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have h_step_55675 : (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, aux_eq_lem_9113]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have aux_sym_10106 : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := eq_of_complex_analytic_lem_13 (complex_analytic_lem_58 τ₀) (complex_deriv_lem_92 h_step_53591)
        (by simp [aux_sym_4384, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, h_step_53591] using this
    rw [h_step_55675, analyticOrderAt_mul ((complex_analytic_lem_58 τ₀).pow 2) h_step_55331,
      analyticOrderAt_pow (complex_analytic_lem_58 τ₀), aux_sym_10106, hinv]
    norm_num
  · have aux_sym_4384 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [aux_sym_10519, h])
    have h_step_53591 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := aux_eq_lem_9113 τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => aux_sym_10519 (ofComplex z)) τ₀ :=
      ((complex_analytic_lem_59 τ₀).pow 3).div (complex_analytic_lem_146 τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := eq_of_complex_analytic_lem_13 hj (complex_deriv_lem_27 τ₀)
      (by simp [aux_sym_4384, h_step_53591, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end AuxNs3019
