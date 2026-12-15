import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section

namespace TorsionPoints.P.PolynomialRingsNs852
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma matrix_eq_lem_372 {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : IsAbsPropPred2 R (a * b) = IsAbsPropPred2 R a * IsAbsPropPred2 R b := by
  ext i k; simp [IsAbsPropPred2, mul_apply]

lemma matrix_eq_zero_lem_264 {R : Type} [Ring R] : IsAbsPropPred2 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [IsAbsPropPred2, one_apply, h]

lemma core_arithmetic_eq_of_matrix_lem_162 (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (IsAbsPropPred2 ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((IsAbsPropPred2 ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, IsAbsPropPred2]

lemma core_arithmetic_eq_of_matrix_lem_636 (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (IsAbsPropPred2 ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, IsAbsPropPred2]

lemma core_arithmetic_eq_of_matrix_lem (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (IsAbsPropPred2 ℝ a * b).map Complex.ofReal = IsAbsPropPred2 ℂ a * b.map Complex.ofReal := by
  ext i k; simp [IsAbsPropPred2, mul_apply]

lemma core_arithmetic_eq_of_matrix_lem_136 (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * IsAbsPropPred2 ℝ a).map Complex.ofReal = b.map Complex.ofReal * IsAbsPropPred2 ℂ a := by
  ext i k; simp [IsAbsPropPred2, mul_apply]

lemma convex_measure_eq_of_bij_lem (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => IsAbsPropPred2 ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => IsAbsPropPred2 ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← matrix_eq_lem_372, Units.inv_mul, matrix_eq_zero_lem_264, one_mulVec]
  · simp only [mulVec_mulVec, ← matrix_eq_lem_372, Units.mul_inv, matrix_eq_zero_lem_264, one_mulVec]

end TorsionPoints.P.PolynomialRingsNs852

open TorsionPoints.P.PolynomialRingsNs852 Matrix in
theorem TorsionPoints.P.matrix_linear_eq_of_mvpoly_poly_lem : TorsionPoints.IsMvpolyPolySumExistsPred10 := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold TorsionPoints.LinearRecurrenceNs4 at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * TorsionPoints.IsAbsPropPred2 ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => TorsionPoints.IsAbsPropPred2 ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_162]
    rw [e]; exact hb.comp (convex_measure_eq_of_bij_lem γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_636, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_636]⟩
  · rw [Matrix.mul_assoc, ← core_arithmetic_eq_of_matrix_lem, hc, core_arithmetic_eq_of_matrix_lem_136, ← Matrix.mul_assoc, hj, Matrix.smul_mul]
