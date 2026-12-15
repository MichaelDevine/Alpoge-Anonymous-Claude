import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem exp_norm_lt_lem {u : ℂ} (hu : u ∈ MatrixLinearNs4) : ‖complexAnalyticDef_42 u‖ < 1 := by
  rw [exp_norm_eq_lem_42, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem core_arithmetic_lt_lem_606 {u : ℂ} (hu : u ∈ MatrixLinearNs4) : complexAnalyticDef_42 u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using exp_norm_lt_lem hu

theorem core_arithmetic_le_lem_3652 {n : ℕ} (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) (k : Fin n) :
    P.sumDef_200 ≤ (P.β u k).im := by
  have h1 := P.prop_fld_328 k (complexAnalyticDef_42 u) (core_arithmetic_lt_lem_606 hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [ArtinGaloisNs1844.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem core_arithmetic_mem_lem_1152 {n : ℕ} (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) (k : Fin n) : P.β u k ∈ MatrixLinearNs4 :=
  lt_of_lt_of_le P.val_fld_6608 (core_arithmetic_le_lem_3652 P hu k)

theorem core_arithmetic_mem_lem_692 (γ : SL(2, ℤ)) (τ : ℍ) : artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem core_arithmetic_eq_lem_21688 (hJ1 : ConvexMeasureNs1344) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ MatrixLinearNs4) : artinGaloisDef_834 (artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ w) = artinGaloisDef_834 w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := core_arithmetic_mem_lem_692 γ τ
  rw [hτ] at h
  rw [h, norm_iff_lem_6, (hJ1.2.1 γ τ).1, ← norm_iff_lem_6, hτ]

theorem core_arithmetic_eq_lem_19118 (hJ1 : ConvexMeasureNs1344) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ MatrixLinearNs4) :
    artinGaloisDef_534 (arithmeticAction γ z) = artinGaloisDef_534 z := by
  funext k
  exact core_arithmetic_eq_lem_21688 hJ1 (γ k) (hz k)

end PolynomialRingsNs360.P.CoreArithmeticNs888
