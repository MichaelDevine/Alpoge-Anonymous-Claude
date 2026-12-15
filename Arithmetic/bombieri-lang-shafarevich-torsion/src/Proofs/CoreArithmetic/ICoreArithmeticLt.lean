import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.MatrixLinear.ConvexMeasureNs502MatrixLinearEq
import Proofs.MatrixLinear.IMatrixLinear1064
import Proofs.MatrixLinear.IMatrixLinearLt
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

namespace MatrixLinearNs1636

theorem core_arithmetic_lt_lem_8 (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem core_arithmetic_lt_lem_456 (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem core_arithmetic_ne_zero_lem_714 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : matrix_linear_le_of_matrix_lem_2 (push g p) (push g r) = push g (matrix_linear_le_of_matrix_lem_2 p r) := by
  rw [matrix_linear_eq_lem_2732, matrix_linear_eq_lem_6314, one_smul]

theorem core_arithmetic_eq_lem_622 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (h_step_hyp_47926 : ∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (matrix_linear_eq_zero_lem_1192 : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have matrix_linear_le_lem_250 : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [core_arithmetic_lt_lem_8, map_add, map_add, core_arithmetic_lt_lem_8, hp, hq]
  have supp_deg_mem_lem : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [core_arithmetic_lt_lem_456, map_smul, map_smul, core_arithmetic_lt_lem_456, hp]
  have h_step_hyp_54576 : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (matrix_linear_le_of_matrix_lem_2 p r)) = push h (θ (matrix_linear_le_of_matrix_lem_2 p r)) := by
    intro p r hp hr
    rw [← core_arithmetic_ne_zero_lem_714, h_step_hyp_47926, hp, hr, h_step_hyp_47926, core_arithmetic_ne_zero_lem_714]
  have PolynomialRingsNs1206 : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := supp_deg_mem_lem e⁻¹ _ h0
    have complexAnalyticDef_42 : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [complexAnalyticDef_42] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := supp_deg_mem_lem e'⁻¹ _ h2
    have complexAnalyticDef_42 : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [matrix_linear_eq_zero_lem_1192]
    rwa [complexAnalyticDef_42] at this
  have CoreArithmeticNs3744 : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := supp_deg_mem_lem (1 / 2) _ (h_step_hyp_54576 _ _ PolynomialRingsNs1206 E2)
    rwa [matrix_linear_lt_lem_120] at this
  exact matrix_linear_prop_lem_1064 (fun q => θ (push g q) = push h (θ q)) matrix_linear_le_lem_250 supp_deg_mem_lem PolynomialRingsNs1206 CoreArithmeticNs3744 E2

theorem matrix_linear_prop_lem_86 {n : ℕ} (α0 : ArtinGaloisNs1844 n) {α α' : ℂ → Fin n → ℂ} (h : CoreArithmeticNs3170 α0 α)
    (he : ∀ u ∈ MatrixLinearNs4, α u = α' u) : CoreArithmeticNs3170 α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem core_arithmetic_eq_lem_25246 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ MatrixLinearNs4) : artin_galois_eq_zero_of_mvpoly_poly_lem_20 (g * h) z = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, mul_smul]

theorem core_arithmetic_eq_lem_12778 {n : ℕ} (γ h_mem_hyp_2934 : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) :
    arithmeticAction γ (matrixLinearDef_112 h_mem_hyp_2934 P u) = matrixLinearDef_112 (γ * h_mem_hyp_2934) P u := by
  funext k
  simp only [arithmeticAction, matrixLinearDef_112, Pi.mul_apply]
  rw [core_arithmetic_eq_lem_25246 _ _ (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k)]

theorem core_arithmetic_eq_lem_24554 (h_step_hyp_42088 : IsMatrixLinearExistsPred608) : IsMatrixLinearNePred8 := by
  intro n X i hi k hk _ θ h_step_hyp_47926 hθ γ hγ
  have h_step_hyp_16832 : ∀ (h_mem_hyp_2934 : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n), Over P X.C →
      CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 h_mem_hyp_2934 P) →
      θ (push (γ i) (matrixLinearDef_296 h_mem_hyp_2934 P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (matrixLinearDef_296 h_mem_hyp_2934 P X.S0 ⟨i, hi⟩)) := by
    intro h_mem_hyp_2934 P hP hg
    have hξ := matrix_linear_eq_lem_7050 n X h_mem_hyp_2934 P hP hg
    have hg' : CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 (γ * h_mem_hyp_2934) P) :=
      matrix_linear_prop_lem_86 _ (hγ _ hg) (fun u hu => core_arithmetic_eq_lem_12778 γ h_mem_hyp_2934 P hu)
    have h_step_hyp_30254 := matrix_linear_eq_lem_7050 n X (γ * h_mem_hyp_2934) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ h_step_hyp_30254
    rw [← matrix_linear_eq_lem_8338 γ h_mem_hyp_2934 P X.S0 ⟨k, hk⟩, ← matrix_linear_eq_lem_8338 γ h_mem_hyp_2934 P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨h_mem_hyp_2934, PolynomialRingsNs244, hP1, hg1, e, he, hx1⟩, ⟨h_step_hyp_49720, BinaryPolynomial, hP2, hg2, e', matrix_linear_eq_zero_lem_1192, hx2⟩⟩ := h_step_hyp_42088 n X i hi
  have h0 := h_step_hyp_16832 h_mem_hyp_2934 PolynomialRingsNs244 hP1 hg1
  have h2 := h_step_hyp_16832 h_step_hyp_49720 BinaryPolynomial hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact core_arithmetic_eq_lem_622 θ h_step_hyp_47926 (γ i) (γ k) e he.ne' h0 e' matrix_linear_eq_zero_lem_1192.ne' h2

end MatrixLinearNs1636

theorem core_arithmetic_eq_lem_22670 (h : IsMatrixLinearExistsPred608) : IsMatrixLinearNePred8 := MatrixLinearNs1636.core_arithmetic_eq_lem_24554 h

end PolynomialRingsNs360.I
