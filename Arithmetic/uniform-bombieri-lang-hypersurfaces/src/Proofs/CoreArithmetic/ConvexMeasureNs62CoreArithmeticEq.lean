module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Proofs.CoreArithmetic.CorollariesCoreArithmeticNe

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_eq_of_matrix_zmod_lem_14 {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have artin_galois_ne_zero_lem_828 : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have h_eq_hyp_6922 : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, artin_galois_ne_zero_lem_828, h_eq_hyp_6922] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, artin_galois_ne_zero_lem_828, h_eq_hyp_6922]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, artin_galois_ne_zero_lem_828, h_eq_hyp_6922] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, artin_galois_ne_zero_lem_828, h_eq_hyp_6922]

theorem CoreArithmeticNs1500.core_arithmetic_eq_of_matrix_det_lem_16 {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : discrMatrixDef τ₂ ≠ 0 ∧ discrMatrixDef τ₂ ≠ 1728) (hS : CoreArithmeticNs1500 σ τ₁ τ₂ S)
    (hS' : CoreArithmeticNs1500 σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : abelianHeightsDef_74 τ₂ ≠ 0 := core_arithmetic_ne_zero_lem_26 deriv_eq_lem_500 τ₂
  have matrix_eq_zero_lem_168 : zmodDef_170 τ₂ = discrMatrixDef τ₂ := core_arithmetic_eq_lem_20694.2.2.2.1 τ₂
  have hc₄ : abelianHeightsDef_246 τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← matrix_eq_zero_lem_168, zmodDef_170, h]
    simp
  have h_ne_zero_hyp_1800 : abelianHeightsDef_328 τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← matrix_eq_zero_lem_168, zmodDef_170, div_eq_iff hΔ, abelianHeightsDef_74, h]
    ring
  have hx : ∀ v, zmodZmodDef_50 p (S'.mulVec v) τ₂ = zmodZmodDef_50 p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [absZmodDef_24] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ h_ne_zero_hyp_1800) h
  have matrix_linear_eq_lem_7668 : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = 0
    · subst core_arithmetic_eq_lem_15176
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (core_arithmetic_prop_lem_1950.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases matrix_linear_eq_lem_7668 v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have h_step_hyp_55104 : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases core_arithmetic_eq_of_matrix_zmod_lem_14 hT with h | h
  · left
    rw [h_step_hyp_55104, h, Matrix.mul_one]
  · right
    rw [h_step_hyp_55104, h, Matrix.mul_neg, Matrix.mul_one]

end Corollaries.ConvexMeasureNs62
