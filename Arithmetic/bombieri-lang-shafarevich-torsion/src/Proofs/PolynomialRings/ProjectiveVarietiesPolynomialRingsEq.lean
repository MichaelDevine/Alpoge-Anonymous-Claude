import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.MatrixLinearNs1352MvpolyPolyLe

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_1682 : CoreArithmeticStruct302 → IsComplexAnalyticEqPred92 := by
  intro matrix_linear_eq_lem_7804 s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 s N d
  have submoduleDef_184 : ∀ (L : Type) [Field L] (φ : A →+* L), mvpoly_poly_log_height_le_lem_8 d (map φ F) = complexAnalyticDef_134 φ (mvpoly_poly_log_height_le_lem_8 d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, complexAnalyticDef_134, coeff_map, coeff_map, he]
  have ms := (matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (matrixDerivCoeffDef_2 I (map φ F)).det = φ (matrixDerivCoeffDef_2 I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := MatrixLinearNs1352.det_sum_eq_of_matrix_lem F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨tensorLiouvilleDef_56, n₂, h₂⟩ := MatrixLinearNs1352.inj_exists_of_matrix_lem E (mvpoly_poly_log_height_le_lem_8 d F)
  obtain ⟨u₃, n₃, h₃⟩ := matrix_linear_eq_lem_7804.val_fld_2086 N n d a b A E _ (mvpoly_poly_log_height_le_lem_8 d F) (tb A F mu).1
  refine ⟨u₁ * tensorLiouvilleDef_56 * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [submoduleDef_184] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [submoduleDef_184]
    exact (h₂ L φ u0.1.2).trans r
  · rw [submoduleDef_184]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end ProjectiveVarieties
