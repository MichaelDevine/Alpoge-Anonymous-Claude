import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372PolynomialRingsNe

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix MatrixLinearNs440
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem card_abs_eq_lem_30 (h1 : coefficientNorm) (h3 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) : IsSubmoduleAbsExistsPred40 := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 4) * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g), CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N h_iff_hyp_74 h_step_hyp_36930 hle coreArithmeticDef_2274 h_step_hyp_35818 hN
  obtain ⟨hcc, -, hQ, diff_det_eq_of_matrix_lem_6, -⟩ := (h1 g).1 τ h_iff_hyp_74.1
  obtain ⟨P, hP⟩ := polynomial_rings_ne_zero_lem_2 _ hQ
  have h_eq_hyp_4996 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at diff_det_eq_of_matrix_lem_6
    exact IsUnit.of_mul_eq_one_right _ diff_det_eq_of_matrix_lem_6
  obtain ⟨st, b, I, hst⟩ := matrix_eq_lem_16 P P⁻¹ (Matrix.mul_nonsing_inv P h_eq_hyp_4996) (Matrix.nonsing_inv_mul P h_eq_hyp_4996)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 τ → ∀ x ∈ matrixLinearDef_666 𝔩, st x ∈ matrixLinearDef_666 𝔩 := by
    intro 𝔩 h_step_hyp_14904 x hx
    have mvpoly_poly_submodule_exists_lem_6 : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (submodule_abs_mem_lem_8 h_step_hyp_14904.2.1 x hx)
    have e : matrixMatrixDef_250 τ * st x = matrixMatrixDef_250 τ * (artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) := by
      rw [hst, matrixMatrixDef_250, Matrix.mul_neg, ← Matrix.mul_assoc, mvpoly_poly_submodule_exists_lem_6, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (artinGaloisDef_132 τ) x, Matrix.mul_assoc _ (artinGaloisDef_132 τ), ← Matrix.mul_assoc (artinGaloisDef_132 τ) (artinGaloisDef_132 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h_step_hyp_14904).1 x hx
  obtain ⟨-, -, -, core_arithmetic_eq_lem_15176, -, hpr⟩ := h5 g 𝔥 τ h_iff_hyp_74
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_step_hyp_44668⟩ := h5 g 𝔫 τ h_step_hyp_36930
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (core_arithmetic_eq_lem_15176 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, -⟩ := hpr N v core_arithmetic_eq_lem_15176
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, -⟩ := h_step_hyp_44668 N₀ v₀ hv₀
  have he : CoreArithmeticInjNs2 (matrixLinearDef_666 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, matrix_linear_eq_lem_9940⟩
  have hp₀ : CoreArithmeticInjNs2 (matrixLinearDef_666 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩
  have val_fld_4070 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : CoreArithmeticInjNs2 (matrixLinearDef_666 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [artin_galois_eq_of_mvpoly_poly_lem_38]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [artin_galois_eq_of_mvpoly_poly_lem_38, hp₀.id x hx, smul_smul, inv_mul_cancel₀ val_fld_4070]
    · rw [artin_galois_eq_of_mvpoly_poly_lem_38, artin_galois_eq_of_mvpoly_poly_lem_38, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_prod_le_hyp_10, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_iff_hyp_74) (hstab 𝔫 h_step_hyp_36930)
    (submodule_le_lem_170 _ fun A hA => submodule_mem_lem_302 (hle hA)) (matrix_linear_mem_lem_1346 coreArithmeticDef_2274) (matrix_linear_eq_zero_of_submodule_abs_lem_2 h_step_hyp_35818)
  refine ⟨D, h_prod_le_hyp_10.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, val_fld_2436⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [matrix_linear_eq_lem_7458]), fun Y hY => ?_⟩
  have h := val_fld_2436 _ (submodule_mem_lem_302 hY)
  rw [← matrix_linear_eq_lem_7458, ← matrix_linear_eq_lem_7458, ← Rat.cast_natCast, ← matrix_linear_eq_zero_lem_526, ← matrix_eq_lem_1460, ← matrix_eq_lem_766, matrix_linear_mem_lem_1104] at h
  exact_mod_cast h

end MatrixLinearNs2372
