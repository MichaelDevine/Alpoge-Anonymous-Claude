import Proofs.MatrixLinear.CurvesMatrixLinear1194
import Proofs.PolynomialRings.CurvesPolynomialRingsNs1692
import Proofs.PolynomialRings.CurvesPolynomialRingsNat
import Proofs.PolynomialRings.CurvesMvpolyPolyCoeff

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial PlacedTensorLiouville Arithmetic2 Arithmetic2.D
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def mvpolyPolyDef_704 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + matrixLinearDef_140 a N) *
      (polynomialRingsDef_518 a N + (3 * N + 1) * (3 * a * N + 1) + matrixLinearDef_140 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + matrixDef_850 a N) *
      (polynomialRingsDef_518 a N + (2 * N + 1) * (2 * a * N + 1) + matrixDef_850 a N + 3)

private theorem polynomial_rings_le_lem_1848 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ polynomialRingsDef_340 a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold polynomialRingsDef_340 polynomialRingsDef_564
  nlinarith

private theorem log_le_lem_1158 (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem mvpoly_poly_finrank_le_lem_12 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MvpolyPolyStruct242 a N ArtinGaloisNs1534 → Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic2.artinGaloisDef E ≤ mvpolyPolyDef_704 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E →
            polynomialRingsDef_340 a N d < p →
          Irreducible (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by
  intro a N d F _ _ hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 _ polyCoeffSumDef_2
  have hN1 : 1 ≤ N := by have := h_mem_hyp_750.N2; omega
  have hC : 1 ≤ polynomialRingsDef_518 a N := Nat.succ_le_of_lt (by unfold polynomialRingsDef_518; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ polynomialRingsDef_518 a N); linarith
  obtain ⟨h_step_hyp_40130, h_step_hyp_12806⟩ := mvpoly_poly_log_le_lem_6 a N F ArtinGaloisNs1534 Λ hΛ h_step_hyp_46990 polyCoeffSumDef_2
  obtain ⟨h_step_hyp_8062, h_le_hyp_10780, h_step_hyp_34152, h_step_hyp_39906⟩ := log_ne_zero_of_finrank_matrix_lem d F hd _ _
    (matrixDef_782 a N (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534)) _ hl h_step_hyp_40130
  obtain ⟨MatrixLinearNs1036, h_step_hyp_22466, h_step_hyp_33096, h_step_hyp_53700⟩ := log_ne_zero_of_finrank_matrix_lem d F hd _ _
    (matrixDef_50 a N (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534)) _ hl h_step_hyp_12806
  have h_step_hyp_34554 : PolynomialRingsNs232 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) := mvpoly_poly_prop_lem_148 h_step_hyp_46990 (algebraMap (𝓞 F) F)
  have h_le_hyp_14450 : (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534).map (mapRingHom (algebraMap (𝓞 F) F)) =
      Curves.mvpolyPolyDef_462 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) := (mvpoly_poly_eq_lem_392 _ ArtinGaloisNs1534).symm
  obtain ⟨polynomial_rings_exists_lem_126, h_ne_zero_hyp_980, hbF, -⟩ := nat_deg_eq_lem_78 h_step_hyp_34554
  have hirr := irred_prop_lem_24 (mvpoly_poly_prop_lem_56 (algebraMap F (AlgebraicClosure F)) h_step_hyp_34554)
      h_mem_hyp_750.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  rw [show Curves.mvpolyPolyDef_462 _ = _ from mvpoly_poly_eq_lem_392 _ _] at hirr
  obtain ⟨h_step_hyp_23442, h_step_hyp_40752⟩ := DerivIrredNatDegStruct F N _ polynomial_rings_exists_lem_126 h_ne_zero_hyp_980 hN1 hirr
  obtain ⟨h_step_hyp_16188, -, h_step_hyp_20812, -⟩ := deriv_exists_lem_12 a N (𝓞 F) (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534) F
    (algebraMap (𝓞 F) F) hN1 (by rw [h_le_hyp_14450]; exact hbF)
  rw [h_le_hyp_14450] at h_step_hyp_16188 h_step_hyp_20812
  have finrankSubmoduleSubmoduleDef_2 := h_step_hyp_16188 fun u w hu _ hR => h_step_hyp_23442 u w hu.1 hR
  have h_eq_hyp_3072 := h_step_hyp_20812 fun x y _ hy hxy => h_step_hyp_40752 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_hyp_8062 * MatrixLinearNs1036, mul_ne_zero h_le_hyp_10780 h_step_hyp_22466, ?_, fun p _ σ h_step_hyp_49208 hkp => ?_⟩
  · calc Arithmetic2.artinGaloisDef (h_step_hyp_8062 * MatrixLinearNs1036) ≤ Arithmetic2.artinGaloisDef h_step_hyp_8062 + Arithmetic2.artinGaloisDef MatrixLinearNs1036 := log_abs_le_lem_188 _ _
      _ ≤ _ := add_le_add (h_step_hyp_34152.trans (log_le_lem_1158 _ _ _ _ Λ hΛ))
          (h_step_hyp_33096.trans (log_le_lem_1158 _ _ _ _ Λ hΛ))
      _ = (mvpolyPolyDef_704 a N d : ℝ) * (1 + Λ) := by unfold mvpolyPolyDef_704; push_cast; ring
  have h_step_hyp_9670 (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : AlgClosureLoc6 p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p E).mp h)
  have rR := h_step_hyp_39906 (AlgClosureLoc6 p) (wittPrimeDef_8.comp σ) (h_step_hyp_9670 h_step_hyp_8062 fun h => h_step_hyp_49208 (dvd_mul_of_dvd_left h MatrixLinearNs1036))
  have IsCoreArithmeticEqPred2478 := h_step_hyp_53700 (AlgClosureLoc6 p) (wittPrimeDef_8.comp σ) (h_step_hyp_9670 MatrixLinearNs1036 fun h => h_step_hyp_49208 (dvd_mul_of_dvd_right h h_step_hyp_8062))
  have sumDef_264 : PolynomialRingsNs232 a N (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by rw [mvpoly_poly_eq_of_witt_lem]; exact mvpoly_poly_prop_lem_148 h_step_hyp_46990 _
  have h_eq_hyp_2620 : (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534).map (mapRingHom (wittPrimeDef_8.comp σ)) = Curves.mvpolyPolyDef_462
      (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by
    rw [mvpoly_poly_eq_of_witt_lem]; exact (mvpoly_poly_eq_lem_392 _ ArtinGaloisNs1534).symm
  obtain ⟨-, hnp, abelian_heights_eq_lem_1782, hwp⟩ := nat_deg_eq_lem_78 sumDef_264
  obtain ⟨-, h_step_hyp_24062, -, h_step_hyp_18232⟩ := deriv_exists_lem_12 a N (𝓞 F) (mvpolyPolyMvpolyDef_408 ArtinGaloisNs1534) (AlgClosureLoc6 p)
    (wittPrimeDef_8.comp σ) hN1 (by rw [h_eq_hyp_2620]; exact abelian_heights_eq_lem_1782)
  rw [h_eq_hyp_2620] at h_step_hyp_24062 h_step_hyp_18232
  have h_lt_hyp_628 : N < p := (polynomial_rings_le_lem_1848 h_mem_hyp_750.a1).trans_lt hkp
  by_contra hni
  rw [sumDef_264.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, core_arithmetic_eq_zero_lem_46, hg0⟩ := hni fun h1 => by
    have := sumDef_264.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨core_arithmetic_exists_lem_828, h_mem_hyp_3830⟩ := DerivNatDegStruct4 (AlgClosureLoc6 p) p a N _ (Curves.mvpolyPolyDef_462 f)
      (Curves.mvpolyPolyDef_462 g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold Curves.mvpolyPolyDef_462; rw [hf.natDegree_map]; omega)
    (by unfold Curves.mvpolyPolyDef_462; rw [hg.natDegree_map]; omega)
    hnp h_lt_hyp_628 hwp
  rcases h_mem_hyp_3830 with ⟨u, w, hu, hw, hR, coeff_ne_zero_of_val_lem⟩ | ⟨x, y, hx, hy, hxy, coeff_ne_zero_of_val_lem⟩
  · have := h_step_hyp_24062 core_arithmetic_exists_lem_828 u w hu hw hR coeff_ne_zero_of_val_lem; omega
  · have := h_step_hyp_18232 x y hx hy hxy coeff_ne_zero_of_val_lem; omega

def mvpolyPolyInjDef_10 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem mvpoly_poly_finrank_le_lem_10 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MvpolyPolyStruct242 a N ArtinGaloisNs1534 → Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic2.artinGaloisDef E ≤ (mvpolyPolyInjDef_10 (matrixLinearDef_1178 combinatoricsGraphDef_424) mvpolyPolyDef_704) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E →
            polynomialRingsDef_340 a N d < p →
          PolynomialRingsStruct34 a N (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_8 (σ α₁)) (wittPrimeDef_8 (σ β₁)) (h_mvpoly_poly_hyp_52.map
              (wittPrimeDef_8.comp σ)) := by
  intro a N d F _ _ hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  obtain ⟨IsPolynomialRingsExistsPred178, h_le_hyp_1616, h_step_hyp_3832, h_step_hyp_38654⟩ :=
    mvpoly_poly_finrank_le_lem_16 a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  obtain ⟨Ei, h_lt_hyp_2190, h_step_hyp_7102, h_step_hyp_60192⟩ :=
    mvpoly_poly_finrank_le_lem_12 a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2
  refine ⟨IsPolynomialRingsExistsPred178 * Ei, mul_ne_zero h_le_hyp_1616 h_lt_hyp_2190, ?_, fun p _ σ h_step_hyp_49208 hkp => ?_⟩
  · calc Arithmetic2.artinGaloisDef (IsPolynomialRingsExistsPred178 * Ei) ≤ Arithmetic2.artinGaloisDef IsPolynomialRingsExistsPred178 + Arithmetic2.artinGaloisDef Ei := log_abs_le_lem_188 _ _
      _ ≤ _ := add_le_add h_step_hyp_3832 h_step_hyp_7102
      _ = _ := by simp only [mvpolyPolyInjDef_10, Nat.cast_add]; ring
  have val_fld_4140 : h_mvpoly_poly_hyp_52.IsHomogeneous (a - 1) :=
    witt_subspace_prop_of_mvpoly_poly_lem_116 (IsFractionRing.injective (𝓞 F) F) h_mem_hyp_750.val_fld_4140
  refine ⟨h_mem_hyp_750.a1, h_mem_hyp_750.N2, ?_, val_fld_4140.map _, h_step_hyp_60192 p σ (fun h => h_step_hyp_49208 (dvd_mul_of_dvd_right h IsPolynomialRingsExistsPred178)) hkp,
    h_step_hyp_38654 p σ (fun h => h_step_hyp_49208 (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [mvpoly_poly_eq_of_witt_lem]
  exact mvpoly_poly_prop_lem_148 h_step_hyp_46990 _

end ExplicitBounds.Curves
