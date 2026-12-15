module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176AbsLe2172
public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticIff

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

theorem norm_ne_zero_lem_26 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ coreArithmeticDef_1772 m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      coreArithmeticDef_2598 (coreArithmeticDef_1466 x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := core_arithmetic_eq_lem_11470 (coreArithmeticDef_1466 x τ)
  obtain ⟨matrix_det_le_of_cont_lem, hm, -⟩ := core_arithmetic_iff_lem_312.mp hx
  have core_arithmetic_exists_lem_828 : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← matrix_det_le_of_cont_lem, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
  have hτ' := core_arithmetic_eq_lem_1288 hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (coreArithmeticDef_1466 x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have core_arithmetic_eq_of_has_deriv_lem : (coreArithmeticDef_1466 x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have diff_det_eq_of_matrix_lem_6 := γ.det_coe
    rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (coreArithmeticDef_1466 x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (coreArithmeticDef_1466 x τ) = denom γ (coreArithmeticDef_1466 x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, core_arithmetic_eq_of_has_deriv_lem, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← matrix_det_le_of_cont_lem]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
    push_cast
    field_simp
    rfl

end CoreArithmeticNs1176
