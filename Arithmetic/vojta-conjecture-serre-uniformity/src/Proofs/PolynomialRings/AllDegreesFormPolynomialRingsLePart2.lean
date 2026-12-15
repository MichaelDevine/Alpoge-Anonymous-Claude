import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart23
import Proofs.PolynomialRings.DMvpolyPoly704
import Proofs.MatrixLinear.DRingMatrixLinearEq
import Proofs.PolynomialRings.DBoxPolynomialRingsEq
import Proofs.MatrixLinear.DHomogenizeDerivSuppCoeff
import Proofs.CoreArithmetic.DCoeffLePred4

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem polynomial_rings_le_lem_888 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  unfold logHeightFinrankDef_2
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem polynomial_rings_le_lem_232 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : mvpolyPolyDef_704 a N 1 ≤ coreArithmeticDef_2712 a N := by
  set s := a + N + 2 with hs
  have witt_subspace_le_lem_560 : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N ≤ 14 * s ^ 3 := by
    unfold polynomialRingsDef_742; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N ≤ 6 * s ^ 3 := by
    unfold matrixDef_812; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : polynomialRingsDef_518 a N ≤ 64 * s ^ 14 := by
    unfold polynomialRingsDef_518
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have h_le_hyp_13608 : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left witt_subspace_le_lem_560 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left witt_subspace_le_lem_560 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have val_mem_lem_44 : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left witt_subspace_le_lem_560 7)
  unfold mvpolyPolyDef_704 coreArithmeticDef_2712
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N) *
          (polynomialRingsDef_518 a N + (3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N) *
          (polynomialRingsDef_518 a N + (2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : polynomialRingsDef_518 a N + (3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : polynomialRingsDef_518 a N + (2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ val_mem_lem_44
    _ = s ^ 24 := by ring

private theorem polynomial_rings_le_lem_20 {a N : ℕ} (ha : 1 ≤ a) : N ≤ polynomialRingsDef_192 a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold polynomialRingsDef_192
  nlinarith

theorem polynomial_rings_eq_lem_5260 : IsIrredEqPred4 coreArithmeticDef_2712 := by
  have h0 := core_arithmetic_eq_lem_5458
  have hp := nat_deg_eq_lem_28
  intro a N F _ _ ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hD
  have hΛ := hD.nonneg
  have h_step_hyp_46990 := hD.form
  have h_mem_hyp_750 := hD.data
  have polyCoeffSumDef_2 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := h_mem_hyp_750.N2; omega
  have hC : 1 ≤ polynomialRingsDef_518 a N := Nat.succ_le_of_lt (by unfold polynomialRingsDef_518; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ polynomialRingsDef_518 a N); linarith
  obtain ⟨h_step_hyp_40130, h_step_hyp_12806⟩ := exp_le_lem_616 a N F ArtinGaloisNs1534 Λ hΛ h_step_hyp_46990 polyCoeffSumDef_2
  obtain ⟨h_step_hyp_8062, h_le_hyp_10780, h_step_hyp_34152, h_step_hyp_39906⟩ := core_arithmetic_eq_lem_22262 F _ _ (matrixDef_396 a N (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534)) _ hl h_step_hyp_40130
  obtain ⟨MatrixLinearNs1036, h_step_hyp_22466, h_step_hyp_33096, h_step_hyp_53700⟩ := core_arithmetic_eq_lem_22262 F _ _ (matrixDef_508 a N (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534)) _ hl h_step_hyp_12806
  have h_step_hyp_34554 : PolynomialRingsNs232 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) := h_step_hyp_46990.abelian_heights_eq_lem_336 (algebraMap (𝓞 F) F)
  have h_le_hyp_14450 : (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534).map (mapRingHom (algebraMap (𝓞 F) F)) = mvpolyPolyCoeffDef_20 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) := (mvpoly_poly_eq_lem_1718 _ ArtinGaloisNs1534).symm
  obtain ⟨polynomial_rings_exists_lem_126, h_ne_zero_hyp_980, hbF, -⟩ := nat_deg_eq_lem_78 h_step_hyp_34554
  have h_eq_hyp_6386 := mvpoly_poly_prop_lem_56 (algebraMap F (AlgebraicClosure F)) h_step_hyp_34554
  have h_eq_hyp_2122 := irred_prop_lem_22 h_eq_hyp_6386 h_mem_hyp_750.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  have h_step_hyp_46700 : mvpolyPolyCoeffDef_20 ((wittMvpolyPolyDef_48 ArtinGaloisNs1534).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (mvpolyPolyCoeffDef_20 (wittMvpolyPolyDef_48 ArtinGaloisNs1534)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := mvpoly_poly_eq_lem_1718 _ _
  rw [h_step_hyp_46700] at h_eq_hyp_2122
  obtain ⟨h_step_hyp_23442, h_step_hyp_40752⟩ := h0 prime_eq_lem_190 F N (mvpolyPolyCoeffDef_20 (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) polynomial_rings_exists_lem_126 h_ne_zero_hyp_980 hN1 h_eq_hyp_2122
  obtain ⟨h_step_hyp_16188, -, h_step_hyp_20812, -⟩ := matrix_linear_eq_lem_8112 a N (𝓞 F) (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) F (algebraMap (𝓞 F) F) hN1 (by rw [h_le_hyp_14450]; exact hbF)
  rw [h_le_hyp_14450] at h_step_hyp_16188 h_step_hyp_20812
  have finrankSubmoduleSubmoduleDef_2 := h_step_hyp_16188 fun u w hu _ hR => h_step_hyp_23442 u w hu.1 hR
  have h_eq_hyp_3072 := h_step_hyp_20812 fun x y _ hy hxy => h_step_hyp_40752 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_hyp_8062 * MatrixLinearNs1036, mul_ne_zero h_le_hyp_10780 h_step_hyp_22466, ?_, ?_⟩
  · have h_le_hyp_9428 := log_le_lem_1158 1 ((3 * N + 1) * (3 * a * N + 1)) (polynomialRingsDef_742 a N) _ Λ hΛ hC
    have artinGaloisDef_1354 := log_le_lem_1158 1 ((2 * N + 1) * (2 * a * N + 1)) (matrixDef_812 a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at h_le_hyp_9428 artinGaloisDef_1354
    calc logHeightFinrankDef_2 (h_step_hyp_8062 * MatrixLinearNs1036) ≤ logHeightFinrankDef_2 h_step_hyp_8062 + logHeightFinrankDef_2 MatrixLinearNs1036 := polynomial_rings_le_lem_888 _ _
      _ ≤ _ := add_le_add (h_step_hyp_34152.trans h_le_hyp_9428) (h_step_hyp_33096.trans artinGaloisDef_1354)
      _ = (mvpolyPolyDef_704 a N 1 : ℝ) * (1 + Λ) := by unfold mvpolyPolyDef_704; push_cast; ring
      _ ≤ (coreArithmeticDef_2712 a N : ℝ) * (1 + Λ) := by
        gcongr
        exact polynomial_rings_le_lem_232 h_mem_hyp_750.a1 h_mem_hyp_750.N2
  · intro p _ σ hu hkp
    have h_step_hyp_9670 : ∀ E : 𝓞 F, IsUnit (σ E) → (wittPrimeDef_28.comp σ) E ≠ 0 := fun E hE =>
      (hE.map wittPrimeDef_28).ne_zero
    have rR := h_step_hyp_39906 (AlgClosureLoc6 p) (wittPrimeDef_28.comp σ) (h_step_hyp_9670 h_step_hyp_8062 (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have IsCoreArithmeticEqPred2478 := h_step_hyp_53700 (AlgClosureLoc6 p) (wittPrimeDef_28.comp σ) (h_step_hyp_9670 MatrixLinearNs1036 (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have h_step_hyp_3616 : PolynomialRingsNs232 a N (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by rw [mvpoly_poly_eq_of_witt_lem]; exact h_step_hyp_46990.abelian_heights_eq_lem_336 _
    have h_eq_hyp_2620 : (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534).map (mapRingHom (wittPrimeDef_28.comp σ)) = mvpolyPolyCoeffDef_20 (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by
      rw [mvpoly_poly_eq_of_witt_lem]; exact (mvpoly_poly_eq_lem_1718 _ ArtinGaloisNs1534).symm
    obtain ⟨-, hnp, abelian_heights_eq_lem_1782, hwp⟩ := nat_deg_eq_lem_78 h_step_hyp_3616
    obtain ⟨-, h_step_hyp_24062, -, h_step_hyp_18232⟩ := matrix_linear_eq_lem_8112 a N (𝓞 F) (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) (AlgClosureLoc6 p) (wittPrimeDef_28.comp σ) hN1 (by rw [h_eq_hyp_2620]; exact abelian_heights_eq_lem_1782)
    rw [h_eq_hyp_2620] at h_step_hyp_24062 h_step_hyp_18232
    have h_lt_hyp_628 : N < p := lt_of_le_of_lt (polynomial_rings_le_lem_20 h_mem_hyp_750.a1) hkp
    by_contra hni
    rw [h_step_hyp_3616.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, core_arithmetic_eq_zero_lem_46, hg0⟩ := hni fun h1 => by
      have := h_step_hyp_3616.deg; rw [h1, natDegree_one] at this; omega
    have hfac : mvpolyPolyCoeffDef_20 (wittMvpolyDef_10 σ ArtinGaloisNs1534) = mvpolyPolyCoeffDef_20 f * mvpolyPolyCoeffDef_20 g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨h_ne_zero_hyp_436, h_mem_hyp_3830⟩ := hp core_arithmetic_eq_lem_5576 (AlgClosureLoc6 p) p a N _ (mvpolyPolyCoeffDef_20 f) (mvpolyPolyCoeffDef_20 g) hfac (hf.map _) (hg.map _)
      (by unfold mvpolyPolyCoeffDef_20; rw [hf.natDegree_map]; omega) (by unfold mvpolyPolyCoeffDef_20; rw [hg.natDegree_map]; omega) hnp h_lt_hyp_628 hwp
    rcases h_mem_hyp_3830 with ⟨u, w, hu, hw', hR, coeff_ne_zero_of_val_lem⟩ | ⟨x, y, hx, hy, hxy, coeff_ne_zero_of_val_lem⟩
    · have := h_step_hyp_24062 h_ne_zero_hyp_436 u w hu hw' hR coeff_ne_zero_of_val_lem; omega
    · have := h_step_hyp_18232 x y hx hy hxy coeff_ne_zero_of_val_lem; omega

end Arithmetic2.AllDegreesForm
