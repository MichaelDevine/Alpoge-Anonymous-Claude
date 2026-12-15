import Proofs.PolynomialRings.IntegralPointsCoeffEq186
import Proofs.PolynomialRings.DMvpolyPoly704
import Proofs.MatrixLinear.DRingMatrixLinearEq
import Proofs.PolynomialRings.DBoxPolynomialRingsEq
import Proofs.MatrixLinear.DFieldDetInjExists
import Proofs.MatrixLinear.DHomogenizeDerivSuppCoeff
import Proofs.CoreArithmetic.DCoeffLePred4

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial PolynomialRingsNs1824
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace CoreArithmeticNs2724

theorem core_arithmetic_eq_lem_22512 {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : WittSubspaceNs8 a N G) : D.CoreArithmeticDerivNs N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem core_arithmetic_le_lem_208 {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : WittSubspaceNs8 a N G) : D.ConvexMeasureNs1494 a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have convexMeasureDef_912 : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem core_arithmetic_le_lem_1746 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.mvpolyPolyDef_704 a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_deg_tot_deg_le_hyp : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h_le_hyp_12264 : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_hyp_9190 : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.polynomialRingsDef_518 a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.polynomialRingsDef_518 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.polynomialRingsDef_742 a N ≤ 11 * (a * N ^ 2) := by
    unfold D.polynomialRingsDef_742; rw [e1]; nlinarith
  have h_step_hyp_3070 : D.matrixDef_812 a N ≤ 4 * (a * N ^ 2) := by
    unfold D.matrixDef_812; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have h_le_hyp_5152 : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_4270 : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.mvpolyPolyDef_704 a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.polynomialRingsDef_742 a N) *
          (D.polynomialRingsDef_518 a N + (3 * N + 1) * (3 * a * N + 1) + D.polynomialRingsDef_742 a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.matrixDef_812 a N) *
          (D.polynomialRingsDef_518 a N + (2 * N + 1) * (2 * a * N + 1) + D.matrixDef_812 a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end CoreArithmeticNs2724

open CoreArithmeticNs2724 in
theorem matrix_linear_eq_lem_4384 : CoreArithmeticNs2724 := by
  have h0 := D.core_arithmetic_eq_lem_5458
  have hp := D.nat_deg_eq_lem_28
  intro a N d F _ _ ArtinGaloisNs1534 Λ hd ha hN h_step_hyp_31806 hB hirr
  have hΛ : 0 ≤ Λ := hB.tensor_liouville_le_lem_6
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.polynomialRingsDef_518 a N := Nat.succ_le_of_lt (by unfold D.polynomialRingsDef_518; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.polynomialRingsDef_518 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.polynomialRingsDef_518 a N); linarith
  have h_ne_zero_hyp_196 : D.mvpolyPolyMvpolyDef_310 (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N ArtinGaloisNs1534) = ArtinGaloisNs1534 := polynomial_rings_eq_of_coeff_nat_deg_lem h_step_hyp_31806.deg.le h_step_hyp_31806.wt
  obtain ⟨h_step_hyp_40130, h_step_hyp_12806⟩ := D.exp_le_lem_616 a N F (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N ArtinGaloisNs1534) Λ hΛ (coeff_eq_lem_304 h_step_hyp_31806) (hB.IsMvpolyPolySuppLePred16 a N)
  rw [h_ne_zero_hyp_196] at h_step_hyp_40130 h_step_hyp_12806
  obtain ⟨h_step_hyp_8062, h_le_hyp_10780, h_step_hyp_34152, h_step_hyp_39906⟩ := D.matrix_linear_eq_lem_12250 d F hd _ _ (D.matrixDef_396 a N ArtinGaloisNs1534) _ hl h_step_hyp_40130
  obtain ⟨MatrixLinearNs1036, h_step_hyp_22466, h_step_hyp_33096, h_step_hyp_53700⟩ := D.matrix_linear_eq_lem_12250 d F hd _ _ (D.matrixDef_508 a N ArtinGaloisNs1534) _ hl h_step_hyp_12806
  have h_le_hyp_14450 := h_step_hyp_31806.map (algebraMap (𝓞 F) F)
  obtain ⟨h_step_hyp_23442, h_step_hyp_40752⟩ := h0 D.prime_eq_lem_190 F N (up ArtinGaloisNs1534) h_le_hyp_14450.monic h_le_hyp_14450.deg hN1 hirr
  obtain ⟨h_step_hyp_16188, -, h_step_hyp_20812, -⟩ := D.matrix_linear_eq_lem_8112 a N (𝓞 F) ArtinGaloisNs1534 F (algebraMap (𝓞 F) F) hN1 (core_arithmetic_eq_lem_22512 h_le_hyp_14450)
  have finrankSubmoduleSubmoduleDef_2 := h_step_hyp_16188 fun u w hu _ hR => h_step_hyp_23442 u w hu.1 hR
  have h_eq_hyp_3072 := h_step_hyp_20812 fun x y _ hy hxy => h_step_hyp_40752 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_hyp_8062 * MatrixLinearNs1036, mul_ne_zero h_le_hyp_10780 h_step_hyp_22466, ?_, ?_⟩
  · calc artinGaloisDef (h_step_hyp_8062 * MatrixLinearNs1036) ≤ artinGaloisDef h_step_hyp_8062 + artinGaloisDef MatrixLinearNs1036 := WittSubspaceNs70.log_abs_le_lem_66 _ _
      _ ≤ _ := add_le_add (h_step_hyp_34152.trans (D.log_le_lem_1158 _ _ _ _ Λ hΛ hC))
          (h_step_hyp_33096.trans (D.log_le_lem_1158 _ _ _ _ Λ hΛ hC))
      _ = (D.mvpolyPolyDef_704 a N d : ℝ) * (1 + Λ) := by unfold D.mvpolyPolyDef_704; push_cast; ring
      _ ≤ ArtinGaloisStruct12 a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold ArtinGaloisStruct12
          exact_mod_cast core_arithmetic_le_lem_1746 ha hN
  · intro p _ φ h_step_hyp_49208 h_lt_hyp_628
    have h_step_hyp_9670 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : AlgClosureLoc6 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p E).mp h)
    have rR := h_step_hyp_39906 (AlgClosureLoc6 p) φ (h_step_hyp_9670 h_step_hyp_8062 fun h => h_step_hyp_49208 (dvd_mul_of_dvd_left h MatrixLinearNs1036))
    have IsCoreArithmeticEqPred2478 := h_step_hyp_53700 (AlgClosureLoc6 p) φ (h_step_hyp_9670 MatrixLinearNs1036 fun h => h_step_hyp_49208 (dvd_mul_of_dvd_right h h_step_hyp_8062))
    have h_eq_hyp_2620 := h_step_hyp_31806.map φ
    obtain ⟨-, h_step_hyp_24062, -, h_step_hyp_18232⟩ := D.matrix_linear_eq_lem_8112 a N (𝓞 F) ArtinGaloisNs1534 (AlgClosureLoc6 p) φ hN1 (core_arithmetic_eq_lem_22512 h_eq_hyp_2620)
    by_contra hni
    rw [h_eq_hyp_2620.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, core_arithmetic_eq_zero_lem_46, hg0⟩ := hni fun h1 => by
      have := h_eq_hyp_2620.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨h_ne_zero_hyp_436, h_mem_hyp_3830⟩ := hp D.core_arithmetic_eq_lem_5576 (AlgClosureLoc6 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      h_eq_hyp_2620.deg h_lt_hyp_628 (core_arithmetic_le_lem_208 h_eq_hyp_2620)
    rcases h_mem_hyp_3830 with ⟨u, w, hu, hw', hR, coeff_ne_zero_of_val_lem⟩ | ⟨x, y, hx, hy, hxy, coeff_ne_zero_of_val_lem⟩
    · have := h_step_hyp_24062 h_ne_zero_hyp_436 u w hu hw' hR coeff_ne_zero_of_val_lem; omega
    · have := h_step_hyp_18232 x y hx hy hxy coeff_ne_zero_of_val_lem; omega

end Arithmetic2.IntegralPoints
