module
public import Proofs.CoreArithmetic.CorollariesDerivEq2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma complex_analytic_eq_lem_416 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma complex_analytic_eq_lem_412 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma discr_eq_lem_86 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analytic_order_eq_of_has_deriv_lem {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem discr_ne_zero_lem_10 : IsAnalyticOrderEqZeroPred := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have h_step_hyp_62490 := (discr_eq_lem_86 τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    h_step_hyp_62490.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have val_fld_2596 : ModularForm.E₄ τ₀ = 0 := by
      simpa [discrMatrixDef, hΔ] using h0
    have h_le_hyp_14786 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro core_arithmetic_eq_lem_23628
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, val_fld_2596, core_arithmetic_eq_lem_23628]
      ring
    have h_eq_hyp_9734 : (fun z : ℂ => discrMatrixDef (ofComplex z) - discrMatrixDef τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, discrMatrixDef, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analytic_order_eq_of_has_deriv_lem (complex_analytic_eq_lem_416 τ₀) (has_deriv_eq_lem_110 val_fld_2596)
        (by simp [h_le_hyp_14786, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, val_fld_2596] using this
    rw [h_eq_hyp_9734, analyticOrderAt_mul ((complex_analytic_eq_lem_416 τ₀).pow 3) h_step_hyp_62490,
      analyticOrderAt_pow (complex_analytic_eq_lem_416 τ₀), h4, hinv]
    norm_num
  · have val_fld_2596 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [discrMatrixDef, h])
    have h_le_hyp_14786 : ModularForm.E₆ τ₀ = 0 := by
      have h := discr_eq_lem_46 τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have h_eq_hyp_9734 : (fun z : ℂ => discrMatrixDef (ofComplex z) - discrMatrixDef τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, discr_eq_lem_46]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have core_arithmetic_eq_lem_23628 : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analytic_order_eq_of_has_deriv_lem (complex_analytic_eq_lem_412 τ₀) (has_deriv_eq_lem_48 h_le_hyp_14786)
        (by simp [val_fld_2596, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, h_le_hyp_14786] using this
    rw [h_eq_hyp_9734, analyticOrderAt_mul ((complex_analytic_eq_lem_412 τ₀).pow 2) h_step_hyp_62490,
      analyticOrderAt_pow (complex_analytic_eq_lem_412 τ₀), core_arithmetic_eq_lem_23628, hinv]
    norm_num
  · have val_fld_2596 : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [discrMatrixDef, h])
    have h_le_hyp_14786 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := discr_eq_lem_46 τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => discrMatrixDef (ofComplex z)) τ₀ :=
      ((complex_analytic_eq_lem_416 τ₀).pow 3).div (discr_eq_lem_86 τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := analytic_order_eq_of_has_deriv_lem hj (discr_has_deriv_eq_lem τ₀)
      (by simp [val_fld_2596, h_le_hyp_14786, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end Corollaries
