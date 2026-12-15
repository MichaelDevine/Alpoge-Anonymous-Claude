import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.PolynomialRings.PolynomialRingsNs224Gen

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs224
open MvPolynomial Set

theorem artin_galois_eq_lem_5272 (matrix_linear_iff_lem_120 : UniformPoints2.MvpolyPolyStruct108) (ideal_prime_eq_lem_30 : UniformPoints2.IsMvpolyPolyIdealIffPred24) (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) : UniformPoints2.IsPolynomialRingsEqPred1022 := by
  rintro ⟨c, cc, hc⟩ artin_galois_ne_zero_lem_116 ⟨B, artinGaloisDef_92, hB⟩
  obtain ⟨R, matrixDef_284, hR⟩ := matrix_linear_iff_lem_120
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((coreArithmeticDef_926 _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), artinGaloisDef_92.comp ((coreArithmeticDef_926 _ _).2 c1 (matrixDef_284.comp c1)).1, ?_⟩
  rintro s K _ _ - n deriv_norm_integral_le_lem z D l u n0 polynomial_rings_iff_lem_218 top ⟨P, P0, Ps, CoreArithmeticNs2170⟩ ⟨convexMeasureDef_642, u0, det_eq_lem_344, polynomial_rings_exists_lem_180⟩ matrixDef_726
  obtain ⟨χ, ir, h_eq_hyp_5502, id⟩ := gen ideal_prime_eq_lem_30 polynomial_rings_iff_lem_218.tb.1 P0 CoreArithmeticNs2170
  obtain ⟨b, complexAnalyticDef_134, matrixLinearDef_666⟩ := hc s n deriv_norm_integral_le_lem χ (h_eq_hyp_5502.trans Ps) ir
  obtain ⟨M, MatrixLinearNs2340, A, dA, matrix_linear_le_lem_2338, polynomial_rings_eq_lem_4492, φ, schemesCurvesDef_408, hφ⟩ := artin_galois_ne_zero_lem_116 K n b z χ id matrixLinearDef_666
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have matrix_linear_le_lem_2088 : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have matrix_linear_lt_lem_352 : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ deriv_norm_integral_le_lem) (complexAnalyticDef_134.trans (Nat.le_succ _)))
  have PolynomialRingsNs498 : aeval z (A 0) ≠ 0 := fun e => (matrix_linear_le_lem_2338 0).1 (div_eq_zero_iff.2 (.inl e))
  have h_step_hyp_19754 : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 id)
    (fun i => by
      split_ifs
      · exact (h_step_hyp_19754 _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((h_step_hyp_19754 _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K polynomial_rings_iff_lem_218.fg (Fin n) _ D polynomial_rings_iff_lem_218 inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self PolynomialRingsNs498⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 polynomial_rings_eq_lem_4492)))) matrix_linear_le_lem_2338
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos convexMeasureDef_642 (Nat.succ_pos _), mul_ne_zero PolynomialRingsNs498 (pow_ne_zero _ u0), tac_step_4 det_eq_lem_344 _ _ fun O o => mvpoly_poly_ne_zero_lem_320 o z h_step_hyp_19754 (h_step_hyp_19754 0), fun j ideal_zmod_eventually_lem => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (polynomial_rings_exists_lem_180 _ (Nat.mul_pos (Nat.succ_pos _) ideal_zmod_eventually_lem)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (matrix_linear_le_lem_2088.trans (Nat.le_add_right _ _))
  · obtain ⟨g, matrixLinearDef_936, hg⟩ := matrixDef_726 trivial m m0
    have := tac_step_4 hg (φ ^ (n + 1)) 1 (w' := fun O => UniformBounds.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (mvpoly_poly_eq_lem _ O) (matrix_linear_lt_lem_352.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ schemesCurvesDef_408) (pow_ne_zero _ matrixLinearDef_936), this⟩
end UniformPoints2.PolynomialRingsNs224
