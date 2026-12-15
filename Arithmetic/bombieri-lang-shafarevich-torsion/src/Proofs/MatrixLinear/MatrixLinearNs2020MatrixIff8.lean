import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.MatrixLinear.CoreArithmeticNs2522SubmoduleMatrixExists

namespace CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs2020

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem matrix_iff_lem_8 {z : Fin g → ℂ} : z ∈ matrixMatrixDef_12 Ω ↔ ∃ l, convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [convex_measure_exists_lem_240, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨_, (e v).symm.trans core_arithmetic_eq_lem_15176⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem matrix_linear_eq_lem_8732 (b : MatrixLinearNs1568 (Fin g) 2) {l : PolynomialRingsStruct384 (Fin g)} (hl : l ∈ MatrixLinearNs2444 (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) l = z := by
  obtain ⟨m, rfl⟩ := core_arithmetic_iff_lem_522.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [IsMatrixSumEqPred2, polynomialRingsDef_1072, coreArithmeticDef_1954, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem matrix_linear_prop_lem_1246 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) 2) :
    MatrixLinearNs1424 Ω (MatrixLinearNs2444 (Fin g)) (2 ^ 2) (wittSubspaceDef_16 Ω 2 (polynomialRingsDef_1072 b)) := by
  have := matrix_linear_eq_lem_756 (h_step_hyp_61992.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h_step_hyp_61992 (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := matrix_linear_eq_lem_8732 b hl
  rw [matrix_linear_eq_lem_7550 h_step_hyp_61992 even_two hl, hz, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) z (by simp)]
  simp [ex]

theorem mvpoly_poly_exists_lem_122 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ polynomial_rings_ne_zero_of_matrix_abs_lem l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    MatrixLinearNs1424 Ω (MatrixLinearNs2444 (Fin g)) (2 ^ 2) F₁ ∧ MatrixLinearNs1424 Ω (MatrixLinearNs2444 (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have IsNormLePred22 : ∀ a b, wittSubspaceDef_16 Ω 2 (polynomialRingsDef_1072 b) a = suppCoeffDef 2 Ω a b := fun a b => by rw [wittSubspaceDef_16, core_arithmetic_lt_lem_436]; rfl
  have E := core_arithmetic_eq_lem_1250 h_step_hyp_61992 even_two two_ne_zero
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, suppCoeffDef 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [h_step_hyp_61992.complex_analytic_eq_lem_190]
    exact smul_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, suppCoeffDef 2 Ω 0 b₀ * suppCoeffDef 2 Ω y b - suppCoeffDef 2 Ω 0 b * suppCoeffDef 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : suppCoeffDef 2 Ω y = (suppCoeffDef 2 Ω y b₀ / suppCoeffDef 2 Ω 0 b₀) • suppCoeffDef 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [h_step_hyp_61992.complex_analytic_eq_lem_190, h_step_hyp_61992.complex_analytic_eq_lem_190, smul_smul, ← eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show convex_measure_exists_lem_240 Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := matrix_iff_lem_8.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, wittSubspaceDef_16 Ω 2 (polynomialRingsDef_1072 b) ∈ submoduleMatrixDef_4 Ω (MatrixLinearNs2444 (Fin g)) (2 ^ 2) := matrix_linear_prop_lem_1246 h_step_hyp_61992
  refine ⟨suppCoeffDef 2 Ω 0 b₀ • wittSubspaceDef_16 Ω 2 (polynomialRingsDef_1072 b) - suppCoeffDef 2 Ω 0 b • wittSubspaceDef_16 Ω 2 (polynomialRingsDef_1072 b₀), wittSubspaceDef_16 Ω 2 (polynomialRingsDef_1072 b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, IsNormLePred22]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, IsNormLePred22] using hb
  · rwa [IsNormLePred22]

end CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs2020
