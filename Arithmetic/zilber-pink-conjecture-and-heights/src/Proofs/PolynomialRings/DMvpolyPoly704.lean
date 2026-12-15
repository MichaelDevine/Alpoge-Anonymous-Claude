import Proofs.CoreArithmetic.DDerivDerivSuppCoeff
import Proofs.PolynomialRings.DArtinGaloisEq
import Proofs.WittSubspace.DMvpolyPolyInj

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def mvpolyPolyDef_704 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N) *
      (polynomialRingsDef_518 a N + (3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N) *
      (polynomialRingsDef_518 a N + (2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N + 3)

theorem mvpoly_poly_eq_lem_1718 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    mvpolyPolyMvpolyDef_310 (G.map (MvPolynomial.map φ)) = (mvpolyPolyMvpolyDef_310 G).map (mapRingHom φ) := by
  unfold mvpolyPolyMvpolyDef_310
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem nat_deg_eq_lem_78 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    (mvpolyPolyCoeffDef_20 G).Monic ∧ (mvpolyPolyCoeffDef_20 G).natDegree = N ∧ CoreArithmeticDerivNs N (a * N) (mvpolyPolyCoeffDef_20 G) ∧ ConvexMeasureNs1494 a (a * N : ℕ) (mvpolyPolyCoeffDef_20 G) := by
  have hc : ∀ i, (mvpolyPolyCoeffDef_20 G).coeff i ≠ 0 → i ≤ N ∧ ((mvpolyPolyCoeffDef_20 G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have convexMeasureDef_912 : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [mvpoly_poly_nat_deg_eq_lem_18 hG]; omega))
    exact ⟨convexMeasureDef_912, by rw [coeff_eq_of_mvpoly_poly_lem_172]; exact nat_deg_le_lem_176 (hG.hom i convexMeasureDef_912)⟩
  refine ⟨nat_deg_eq_lem_58 hG, mvpoly_poly_nat_deg_eq_lem_18 hG, ⟨(mvpoly_poly_nat_deg_eq_lem_18 hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (mvpolyPolyCoeffDef_20 G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((mvpolyPolyCoeffDef_20 G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem polynomial_rings_le_lem_1848 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ polynomialRingsDef_92 a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold polynomialRingsDef_92 polynomialRingsDef_192
  nlinarith

theorem log_le_lem_1158 (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem mvpoly_poly_prop_lem_56 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    PolynomialRingsNs232 a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem polynomial_rings_prop_lem_1188 (hb : IsDerivExistsPred12) (hs : IsMvpolyPolyLogLePred) (hr : IsFinrankMatrixLogExistsPred) (hk : DerivIrredStruct2) (hw : NatDegStruct38) :
    IsMvpolyPolyFinrankNeZeroPred mvpolyPolyDef_704 := by
  have h0 := core_arithmetic_eq_lem_5458
  have hp := nat_deg_eq_lem_28
  intro a N d F _ _ hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2
  have hN1 : 1 ≤ N := by have := h_mem_hyp_750.N2; omega
  have hC : 1 ≤ polynomialRingsDef_518 a N := Nat.succ_le_of_lt (by unfold polynomialRingsDef_518; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ polynomialRingsDef_518 a N); linarith
  obtain ⟨h_step_hyp_40130, h_step_hyp_12806⟩ := hs a N F ArtinGaloisNs1534 Λ hΛ h_step_hyp_46990 polyCoeffSumDef_2
  obtain ⟨h_step_hyp_8062, h_le_hyp_10780, h_step_hyp_34152, h_step_hyp_39906⟩ := hr d F hd _ _ (matrixDef_396 a N (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534)) _ hl h_step_hyp_40130
  obtain ⟨MatrixLinearNs1036, h_step_hyp_22466, h_step_hyp_33096, h_step_hyp_53700⟩ := hr d F hd _ _ (matrixDef_508 a N (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534)) _ hl h_step_hyp_12806
  have h_step_hyp_34554 : PolynomialRingsNs232 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) := h_step_hyp_46990.abelian_heights_eq_lem_336 (algebraMap (𝓞 F) F)
  have h_le_hyp_14450 : (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534).map (mapRingHom (algebraMap (𝓞 F) F)) = mvpolyPolyCoeffDef_20 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) := (mvpoly_poly_eq_lem_1718 _ ArtinGaloisNs1534).symm
  obtain ⟨polynomial_rings_exists_lem_126, h_ne_zero_hyp_980, hbF, -⟩ := nat_deg_eq_lem_78 h_step_hyp_34554
  have h_eq_hyp_6386 := mvpoly_poly_prop_lem_56 (algebraMap F (AlgebraicClosure F)) h_step_hyp_34554
  have h_eq_hyp_2122 := irred_prop_lem_22 h_eq_hyp_6386 h_mem_hyp_750.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  have h_step_hyp_46700 : mvpolyPolyCoeffDef_20 ((wittMvpolyPolyDef_48 ArtinGaloisNs1534).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (mvpolyPolyCoeffDef_20 (wittMvpolyPolyDef_48 ArtinGaloisNs1534)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := mvpoly_poly_eq_lem_1718 _ _
  rw [h_step_hyp_46700] at h_eq_hyp_2122
  obtain ⟨h_step_hyp_23442, h_step_hyp_40752⟩ := h0 hk F N (mvpolyPolyCoeffDef_20 (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) polynomial_rings_exists_lem_126 h_ne_zero_hyp_980 hN1 h_eq_hyp_2122
  obtain ⟨h_step_hyp_16188, -, h_step_hyp_20812, -⟩ := hb a N (𝓞 F) (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) F (algebraMap (𝓞 F) F) hN1 (by rw [h_le_hyp_14450]; exact hbF)
  rw [h_le_hyp_14450] at h_step_hyp_16188 h_step_hyp_20812
  have finrankSubmoduleSubmoduleDef_2 := h_step_hyp_16188 fun u w hu _ hR => h_step_hyp_23442 u w hu.1 hR
  have h_eq_hyp_3072 := h_step_hyp_20812 fun x y _ hy hxy => h_step_hyp_40752 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_hyp_8062 * MatrixLinearNs1036, mul_ne_zero h_le_hyp_10780 h_step_hyp_22466, ?_, ?_⟩
  · calc artinGaloisDef (h_step_hyp_8062 * MatrixLinearNs1036) ≤ artinGaloisDef h_step_hyp_8062 + artinGaloisDef MatrixLinearNs1036 := WittSubspaceNs70.log_abs_le_lem_66 _ _
      _ ≤ _ := add_le_add (h_step_hyp_34152.trans (log_le_lem_1158 _ _ _ _ Λ hΛ hC)) (h_step_hyp_33096.trans (log_le_lem_1158 _ _ _ _ Λ hΛ hC))
      _ = (mvpolyPolyDef_704 a N d : ℝ) * (1 + Λ) := by unfold mvpolyPolyDef_704; push_cast; ring
  · intro p _ σ h_step_hyp_49208 hkp
    have h_step_hyp_9670 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : AlgClosureLoc6 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p E).mp h)
    have rR := h_step_hyp_39906 (AlgClosureLoc6 p) (wittPrimeDef_28.comp σ) (h_step_hyp_9670 h_step_hyp_8062 fun h => h_step_hyp_49208 (dvd_mul_of_dvd_left h MatrixLinearNs1036))
    have IsCoreArithmeticEqPred2478 := h_step_hyp_53700 (AlgClosureLoc6 p) (wittPrimeDef_28.comp σ) (h_step_hyp_9670 MatrixLinearNs1036 fun h => h_step_hyp_49208 (dvd_mul_of_dvd_right h h_step_hyp_8062))
    have h_step_hyp_3616 : PolynomialRingsNs232 a N (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by rw [mvpoly_poly_eq_of_witt_lem]; exact h_step_hyp_46990.abelian_heights_eq_lem_336 _
    have h_eq_hyp_2620 : (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534).map (mapRingHom (wittPrimeDef_28.comp σ)) = mvpolyPolyCoeffDef_20 (wittMvpolyDef_10 σ ArtinGaloisNs1534) := by
      rw [mvpoly_poly_eq_of_witt_lem]; exact (mvpoly_poly_eq_lem_1718 _ ArtinGaloisNs1534).symm
    obtain ⟨-, hnp, abelian_heights_eq_lem_1782, hwp⟩ := nat_deg_eq_lem_78 h_step_hyp_3616
    obtain ⟨-, h_step_hyp_24062, -, h_step_hyp_18232⟩ := hb a N (𝓞 F) (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) (AlgClosureLoc6 p) (wittPrimeDef_28.comp σ) hN1 (by rw [h_eq_hyp_2620]; exact abelian_heights_eq_lem_1782)
    rw [h_eq_hyp_2620] at h_step_hyp_24062 h_step_hyp_18232
    have h_lt_hyp_628 : N < p := lt_of_le_of_lt (polynomial_rings_le_lem_1848 h_mem_hyp_750.a1) hkp
    by_contra hni
    rw [h_step_hyp_3616.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, core_arithmetic_eq_zero_lem_46, hg0⟩ := hni fun h1 => by
      have := h_step_hyp_3616.deg; rw [h1, natDegree_one] at this; omega
    have hfac : mvpolyPolyCoeffDef_20 (wittMvpolyDef_10 σ ArtinGaloisNs1534) = mvpolyPolyCoeffDef_20 f * mvpolyPolyCoeffDef_20 g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨h_ne_zero_hyp_436, h_mem_hyp_3830⟩ := hp hw (AlgClosureLoc6 p) p a N _ (mvpolyPolyCoeffDef_20 f) (mvpolyPolyCoeffDef_20 g) hfac (hf.map _) (hg.map _)
      (by unfold mvpolyPolyCoeffDef_20; rw [hf.natDegree_map]; omega) (by unfold mvpolyPolyCoeffDef_20; rw [hg.natDegree_map]; omega) hnp h_lt_hyp_628 hwp
    rcases h_mem_hyp_3830 with ⟨u, w, hu, hw', hR, coeff_ne_zero_of_val_lem⟩ | ⟨x, y, hx, hy, hxy, coeff_ne_zero_of_val_lem⟩
    · have := h_step_hyp_24062 h_ne_zero_hyp_436 u w hu hw' hR coeff_ne_zero_of_val_lem; omega
    · have := h_step_hyp_18232 x y hx hy hxy coeff_ne_zero_of_val_lem; omega

end Arithmetic2.D
