import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.ConvexMeasureNs502

open MvPolynomial

noncomputable section

theorem polynomial_rings_eq_lem_546 {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem ξ (X k) = PolynomialRingsNs360.I.mvpolyPolyDef_1004 (ξ k) k := by
  simp [PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem, mkDerivation_X]

theorem polynomial_rings_eq_lem_5940 {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem ξ (PolynomialRingsNs360.I.mvpolyPolyDef_1004 p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * PolynomialRingsNs360.I.mvpolyPolyDef_1004 (ξ k) k := by
  simp only [PolynomialRingsNs360.I.mvpolyPolyDef_1004, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, polynomial_rings_eq_lem_546, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem polynomial_rings_eq_lem_3376 {σ : Type} (ξ val_fld_48 : σ → Fin 3 → ℚ) :
    PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem (ξ + val_fld_48) = PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem ξ + PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem val_fld_48 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, polynomial_rings_eq_lem_546, PolynomialRingsNs360.I.mvpolyPolyDef_1004, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem polynomial_rings_eq_lem_5248 {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem (q • ξ) = (q : ℂ) • PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, polynomial_rings_eq_lem_546, PolynomialRingsNs360.I.mvpolyPolyDef_1004, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem schemes_curves_eq_zero_of_separable_lem {σ : Type} : PolynomialRingsNs360.I.deriv_sum_eq_of_coeff_lem (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [polynomial_rings_eq_lem_546, PolynomialRingsNs360.I.mvpolyPolyDef_1004]

theorem mvpoly_poly_mem_lem_310 {n : ℕ} (α0 : PolynomialRingsNs360.ArtinGaloisNs1844 n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0 :=
  fun u _ => by simp

theorem polynomial_rings_mem_of_mvpoly_poly_lem_222 {n : ℕ} {α0 : PolynomialRingsNs360.ArtinGaloisNs1844 n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0) (h' : Q' ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0) : Q + Q' ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_88 {n : ℕ} {α0 : PolynomialRingsNs360.ArtinGaloisNs1844 n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0) (h' : Q' ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0) : Q - Q' ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_212 {n : ℕ} {α0 : PolynomialRingsNs360.ArtinGaloisNs1844 n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0) : c • Q ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end PolynomialRingsNs360.I.ConvexMeasureNs502

namespace PolynomialRingsNs360.I

open MvPolynomial

theorem mvpoly_poly_matrix_eq_lem_60 : PolynomialRingsNs360.I.MatrixLinearStruct142 := by
  intro σ ξ val_fld_48
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [ConvexMeasureNs502.polynomial_rings_eq_lem_546]
  simp only [ConvexMeasureNs502.polynomial_rings_eq_lem_5940]
  simp only [PolynomialRingsNs360.I.matrixDef_452, PolynomialRingsNs360.I.matrix_linear_le_of_matrix_lem_2, PolynomialRingsNs360.I.mvpolyPolyDef_1004,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem polynomial_rings_eq_lem_1172 : PolynomialRingsNs360.I.IsMatrixLinearMemPred24 := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [ConvexMeasureNs502.schemes_curves_eq_zero_of_separable_lem]
    exact ConvexMeasureNs502.mvpoly_poly_mem_lem_310 α0 S0
  · intro ξ hξ val_fld_48 h_step_hyp_30254 Q hQ
    rw [ConvexMeasureNs502.polynomial_rings_eq_lem_3376, Derivation.add_apply]
    exact ConvexMeasureNs502.polynomial_rings_mem_of_mvpoly_poly_lem_222 (hξ Q hQ) (h_step_hyp_30254 Q hQ)
  · intro q ξ hξ Q hQ
    rw [ConvexMeasureNs502.polynomial_rings_eq_lem_5248, Derivation.smul_apply]
    exact ConvexMeasureNs502.polynomial_rings_mem_of_mvpoly_poly_lem_212 _ (hξ Q hQ)
  · intro ξ hξ val_fld_48 h_step_hyp_30254 Q hQ
    rw [PolynomialRingsNs360.I.mvpoly_poly_matrix_eq_lem_60, Derivation.commutator_apply]
    exact ConvexMeasureNs502.polynomial_rings_mem_of_mvpoly_poly_lem_88 (hξ _ (h_step_hyp_30254 Q hQ)) (h_step_hyp_30254 _ (hξ Q hQ))

end PolynomialRingsNs360.I
