import Proofs.PolynomialRings.AllDegreesIdealNormIdeal
import Proofs.CoreArithmetic.IntegralPointsCoreArithmeticEq
import Proofs.PolynomialRings.IntegralPointsMvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceRingNsRingDeriv64
import Proofs.WittSubspace.IntegralPointsWittMvpoly38
import Proofs.CombinatoricsGraph.AllDegreesCoreArithmetic1018
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart23

noncomputable section
namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial PlacedTensorLiouville WittSubspaceRingNs
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open D (matrixCoeffDef_24 matrixDef_816 matrix_linear_eq_lem_11974 nat_deg_le_lem_80 nat_deg_le_lem_130)
open WittSubspaceNs70 (logHeightFinrankDef_2)
open AllDegreesForm (core_arithmetic_eq_lem_22262)

theorem matrix_linear_eq_lem_2734 : PolynomialRingsNs338 := polynomial_rings_le_lem_1458 combinatorics_graph_eq_lem_1054

theorem matrix_linear_eq_zero_lem_1218 : IsFinrankCoeffNatDegExistsPred2 := by
  intro n N F _ _ A B L h_ne_zero_hyp_1368 hAn h_le_hyp_1628 hA hB hR
  classical
  have hz : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by simp [logHeightFinrankDef_2, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := matrixCoeffDef_24 n A.natDegree A B with hM
  have hMb : ∀ i j, logHeightFinrankDef_2 (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, h_step_hyp_23638, hl₁, hK₁⟩ := core_arithmetic_eq_lem_22262 F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with h_step_hyp_8892
  obtain ⟨E₂, h_step_hyp_29610, hl₂, hK₂⟩ := core_arithmetic_eq_lem_22262 F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero h_step_hyp_23638 h_step_hyp_29610, ?_, fun K _ φ hE => ?_⟩
  · have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have prop_fld_1452 : 0 ≤ (n : ℝ) * L := mul_nonneg core_arithmetic_le_lem_1142 hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : logHeightFinrankDef_2 E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : logHeightFinrankDef_2 E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc logHeightFinrankDef_2 (E₁ * E₂) ≤ logHeightFinrankDef_2 E₁ + logHeightFinrankDef_2 E₂ := polynomial_rings_le_lem_316 _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have witt_subspace_eq_zero_lem_174 : M₀.map φ = 0 := by
        ext i j
        simp only [h_step_hyp_8892, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 h_ne_zero_hyp_1368))
      rw [witt_subspace_eq_zero_lem_174, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have IsPolyCoeffNatDegLePred6 : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have coeff_ne_zero_of_val_lem : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨coeff_ne_zero_of_val_lem, fun h h₁ h₂ => ?_⟩
    have k₁ := nat_deg_le_lem_80 (e := n) IsPolyCoeffNatDegLePred6.le coeff_ne_zero_of_val_lem (natDegree_map_le.trans h_le_hyp_1628) h₁ h₂
    have k₂ := nat_deg_le_lem_130 (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 h_ne_zero_hyp_1368) (natDegree_map_le.trans h_le_hyp_1628)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, matrix_linear_eq_lem_11974, matrix_linear_eq_lem_11974] at k₄
    omega

open IntegralPoints.CoreArithmeticNs2724 PolynomialRingsNs1824 in
theorem matrix_linear_eq_lem_4384 : CoreArithmeticNs2724 := by
  have h0 := D.core_arithmetic_eq_lem_5458
  have hp := D.nat_deg_eq_lem_28
  intro a N F _ _ ArtinGaloisNs1534 Λ ha hN h_step_hyp_31806 hB hirr
  have hΛ : 0 ≤ Λ := hB.tensor_liouville_le_lem_6
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.polynomialRingsDef_518 a N := Nat.succ_le_of_lt (by unfold D.polynomialRingsDef_518; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.polynomialRingsDef_518 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.polynomialRingsDef_518 a N); linarith
  have h_ne_zero_hyp_196 : D.mvpolyPolyMvpolyDef_310 (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N ArtinGaloisNs1534) = ArtinGaloisNs1534 := polynomial_rings_eq_of_coeff_nat_deg_lem h_step_hyp_31806.deg.le h_step_hyp_31806.wt
  obtain ⟨h_step_hyp_40130, h_step_hyp_12806⟩ := D.exp_le_lem_616 a N F (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N ArtinGaloisNs1534) Λ hΛ (coeff_eq_lem_304 h_step_hyp_31806) (hB.IsMvpolyPolySuppLePred16 a N)
  rw [h_ne_zero_hyp_196] at h_step_hyp_40130 h_step_hyp_12806
  obtain ⟨h_step_hyp_8062, h_le_hyp_10780, h_step_hyp_34152, h_step_hyp_39906⟩ := core_arithmetic_eq_lem_22262 F _ _ (D.matrixDef_396 a N ArtinGaloisNs1534) _ hl h_step_hyp_40130
  obtain ⟨MatrixLinearNs1036, h_step_hyp_22466, h_step_hyp_33096, h_step_hyp_53700⟩ := core_arithmetic_eq_lem_22262 F _ _ (D.matrixDef_508 a N ArtinGaloisNs1534) _ hl h_step_hyp_12806
  have h_le_hyp_14450 := h_step_hyp_31806.map (algebraMap (𝓞 F) F)
  obtain ⟨h_step_hyp_23442, h_step_hyp_40752⟩ := h0 D.prime_eq_lem_190 F N (up ArtinGaloisNs1534) h_le_hyp_14450.monic h_le_hyp_14450.deg hN1 hirr
  obtain ⟨h_step_hyp_16188, -, h_step_hyp_20812, -⟩ := D.matrix_linear_eq_lem_8112 a N (𝓞 F) ArtinGaloisNs1534 F (algebraMap (𝓞 F) F) hN1 (core_arithmetic_eq_lem_22512 h_le_hyp_14450)
  have finrankSubmoduleSubmoduleDef_2 := h_step_hyp_16188 fun u w hu _ hR => h_step_hyp_23442 u w hu.1 hR
  have h_eq_hyp_3072 := h_step_hyp_20812 fun x y _ hy hxy => h_step_hyp_40752 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_hyp_8062 * MatrixLinearNs1036, mul_ne_zero h_le_hyp_10780 h_step_hyp_22466, ?_, ?_⟩
  · have IsCoreArithmeticEqPred2272 := fun m n => D.log_le_lem_1158 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at IsCoreArithmeticEqPred2272
    calc logHeightFinrankDef_2 (h_step_hyp_8062 * MatrixLinearNs1036) ≤ logHeightFinrankDef_2 h_step_hyp_8062 + logHeightFinrankDef_2 MatrixLinearNs1036 := polynomial_rings_le_lem_316 _ _
      _ ≤ _ := add_le_add (h_step_hyp_34152.trans (IsCoreArithmeticEqPred2272 _ _)) (h_step_hyp_33096.trans (IsCoreArithmeticEqPred2272 _ _))
      _ = (D.mvpolyPolyDef_704 a N 1 : ℝ) * (1 + Λ) := by unfold D.mvpolyPolyDef_704; push_cast; ring
      _ ≤ ArtinGaloisStruct12 a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold ArtinGaloisStruct12
          exact_mod_cast core_arithmetic_le_lem_1746 (d := 1) ha hN
  · intro p _ φ h_step_hyp_49208 h_lt_hyp_628
    rw [map_mul] at h_step_hyp_49208
    have rR := h_step_hyp_39906 (AlgClosureLoc6 p) φ (left_ne_zero_of_mul h_step_hyp_49208)
    have IsCoreArithmeticEqPred2478 := h_step_hyp_53700 (AlgClosureLoc6 p) φ (right_ne_zero_of_mul h_step_hyp_49208)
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

theorem matrix_linear_le_lem_1824 : ArtinGaloisNs3078 := by
  intro a N l F _ _ ArtinGaloisNs1534 m0 z Λ L hS hD hirr hB hl hm0 h_step_hyp_21172 hz2 hx0 hw0 h_step_hyp_5482 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h_le_hyp_6862 : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have h_le_hyp_4022 : 0 ≤ L := (WittSubspaceNs70.log_height_ne_zero_lem_4 _).trans h_step_hyp_21172
  obtain ⟨h_lt_hyp_1598, hBD, h_le_hyp_7698⟩ := deriv_prop_of_log_lem hS hB hl ha hN
  have h_tot_deg_le_hyp_62 : (derivative ArtinGaloisNs1534).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨h_mem_hyp_2284, h_step_hyp_34548⟩ := matrix_linear_eq_lem_2734 a N F ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) (2 * Λ + ArtinGaloisStruct12 a N 1) ha hN hS h_tot_deg_le_hyp_62
    (deriv_coeff_nat_deg_le_lem_10 hS) h_le_hyp_7698 hBD
  obtain ⟨h_step_hyp_20692, hBc⟩ := matrix_linear_eq_lem_2734 a N F ArtinGaloisNs1534 (derivDef_64 l ArtinGaloisNs1534) (2 * Λ + ArtinGaloisStruct12 a N 1) ha hN hS
    (nat_deg_le_lem_114 hS l) (coeff_nat_deg_le_lem_84 hS l) h_le_hyp_7698 h_lt_hyp_1598
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A, A = norm_integral_eq_of_measurable_lem ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) := ⟨_, rfl⟩
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B, B = norm_integral_eq_of_measurable_lem ArtinGaloisNs1534 (derivDef_64 l ArtinGaloisNs1534) := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs260, h_step_hyp_18594⟩ : ∃ MatrixLinearNs260 : ℝ, MatrixLinearNs260 = ArtinGaloisStruct12 a N 1 ^ 4 * (1 + (2 * Λ + ArtinGaloisStruct12 a N 1)) := ⟨_, rfl⟩
  rw [← h_step_hyp_60346] at h_mem_hyp_2284 h_step_hyp_34548
  rw [← h_step_hyp_21066] at h_step_hyp_20692 hBc
  rw [← h_step_hyp_18594] at h_step_hyp_34548 hBc
  have h_step_hyp_49938 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = norm_integral_eq_of_measurable_lem (ArtinGaloisNs1534.map (mapRingHom ψ)) (derivative (ArtinGaloisNs1534.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [h_step_hyp_60346, witt_subspace_eq_lem_3198 ψ hS.monic, derivative_map]
  have h_step_hyp_47898 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = norm_integral_eq_of_measurable_lem (ArtinGaloisNs1534.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (ArtinGaloisNs1534.map (mapRingHom ψ)) - D.matrix_det_sum_eq_lem (ArtinGaloisNs1534.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [h_step_hyp_21066, witt_subspace_eq_lem_3198 ψ hS.monic, deriv_eq_lem_460]
    rfl
  have h_ne_zero_hyp_1368 : A ≠ 0 := by
    intro h
    have e := h_step_hyp_49938 F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨CoreArithmeticNs3744, val_fld_2826, h_step_hyp_40912, h_step_hyp_55862⟩ := matrix_linear_eq_zero_lem_1218 (a * N ^ 2) N F A B MatrixLinearNs260 h_ne_zero_hyp_1368 h_mem_hyp_2284 h_step_hyp_20692 h_step_hyp_34548 hBc (by
    intro h h1 h2
    have e1 := h_step_hyp_49938 F (algebraMap (𝓞 F) F)
    have e2 := h_step_hyp_47898 F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (norm_integral_eq_of_measurable_lem (ArtinGaloisNs1534.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (ArtinGaloisNs1534.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, val_fld_1674, h_step_hyp_11048, h_step_hyp_30638⟩ := matrix_linear_eq_lem_4384 a N F ArtinGaloisNs1534 Λ ha hN hS hB hirr
  obtain ⟨contDerivSumDef, h_eq_hyp_6942⟩ : ∃ contDerivSumDef : 𝓞 F,
      contDerivSumDef = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have h_step_hyp_38656 : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have h_ne_zero_hyp_696 : contDerivSumDef ≠ 0 := by
    intro h
    have e := coeff_sum_mem_of_nat_deg_lem_24 (algebraMap (𝓞 F) F) A h_mem_hyp_2284 (2 * N) (z 0) (z 2) h_step_hyp_38656
    rw [← h_eq_hyp_6942, h, map_zero, h_step_hyp_49938 F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ h_step_hyp_38656 h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : ArtinGaloisStruct12 a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold ArtinGaloisStruct12; push_cast; ring
  have h_step_hyp_2810 : MatrixLinearNs260 = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [h_step_hyp_18594, hb1]
  have h_le_hyp_10608 : 0 ≤ MatrixLinearNs260 := by rw [h_step_hyp_2810]; exact mul_nonneg (by positivity) (by positivity)
  have h_step_hyp_15576 : logHeightFinrankDef_2 (z 2) ≤ L := by nlinarith [WittSubspaceNs70.log_height_ne_zero_lem_4 (z 2)]
  have h_abs_hyp_36 : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      logHeightFinrankDef_2 (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ MatrixLinearNs260 + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := polynomial_rings_le_lem_316 (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := polynomial_rings_le_lem_316 (A.coeff j) (z 0 ^ j)
    have h3 := abs_le_lem_486 (z 0) j
    have h4 := abs_le_lem_486 (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := h_step_hyp_34548 j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * logHeightFinrankDef_2 (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * logHeightFinrankDef_2 (z 2)) := by push_cast; ring
    have core_arithmetic_eq_lem_23628 : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * logHeightFinrankDef_2 (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * logHeightFinrankDef_2 (z 0) ≤ j * L := mul_le_mul_of_nonneg_left h_step_hyp_21172 (Nat.cast_nonneg _)
    have h_dvd_hyp_98 : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have h_le_hyp_8258 : logHeightFinrankDef_2 contDerivSumDef ≤ MatrixLinearNs260 + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have polynomial_rings_eq_lem_496 : 0 ≤ MatrixLinearNs260 + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.log_card_sum_le_lem_32 _ _ polynomial_rings_eq_lem_496 h_abs_hyp_36
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [h_eq_hyp_6942]
    exact this
  have h_eq_hyp_1426 : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := exp_le_lem_402 (e := 1) h_eq_hyp_1426 le_rfl h_le_hyp_6862 h_le_hyp_4022 h_step_hyp_2810
  simp only [mul_one, one_mul] at hfin
  push_cast at h_step_hyp_40912
  refine ⟨CoreArithmeticNs3744 * E2 * (z 0 * (z 2 * (m0 * contDerivSumDef))),
    mul_ne_zero (mul_ne_zero val_fld_2826 val_fld_1674) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero h_step_hyp_5482 h_ne_zero_hyp_696))), ?_, ?_⟩
  · rw [hb1] at h_step_hyp_11048 ⊢
    linarith [polynomial_rings_le_lem_316 (CoreArithmeticNs3744 * E2) (z 0 * (z 2 * (m0 * contDerivSumDef))), polynomial_rings_le_lem_316 CoreArithmeticNs3744 E2, polynomial_rings_le_lem_316 (z 0) (z 2 * (m0 * contDerivSumDef)),
      polynomial_rings_le_lem_316 (z 2) (m0 * contDerivSumDef), polynomial_rings_le_lem_316 m0 contDerivSumDef]
  · intro p _ σ h_not_hyp_164 h_lt_hyp_628
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* AlgClosureLoc6 p, ψ = (D.wittPrimeDef_28 (p := p) (K := AlgClosureLoc6 p)).comp σ := ⟨_, rfl⟩
    have h_step_hyp_46412 : ∀ u, ψ u = D.wittPrimeDef_28 (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (CoreArithmeticNs3744 * E2 * (z 0 * (z 2 * (m0 * contDerivSumDef)))) ≠ 0 := by
      rw [h_step_hyp_46412]; exact (h_not_hyp_164.map D.wittPrimeDef_28).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨h_step_hyp_58538, h_step_hyp_34440⟩, h_step_hyp_36518, h_tendsto_hyp_114, h_eq_hyp_5456, h_det_eq_hyp_20⟩ := hM
    obtain ⟨h_poly_hyp_66, h_iff_hyp_58⟩ := h_step_hyp_55862 (AlgClosureLoc6 p) ψ h_step_hyp_58538
    have h_eq_hyp_2620 : (ArtinGaloisNs1534.map (mapRingHom σ)).map (mapRingHom (D.wittPrimeDef_28 (p := p) (K := AlgClosureLoc6 p))) = ArtinGaloisNs1534.map (mapRingHom ψ) := by
      rw [hψ]; exact witt_subspace_eq_lem_2606 σ _ ArtinGaloisNs1534
    refine ⟨artin_galois_eq_lem_7714 σ hS, ?_, ?_, ?_, h_step_hyp_46412 _ ▸ h_step_hyp_36518, h_step_hyp_46412 _ ▸ h_tendsto_hyp_114, h_step_hyp_46412 _ ▸ h_eq_hyp_5456, ?_⟩
    · rw [h_eq_hyp_2620]
      exact ⟨ha, hN, artin_galois_eq_lem_7714 ψ hS, by rw [← h_step_hyp_49938 (AlgClosureLoc6 p) ψ]; exact h_poly_hyp_66,
        fun h h1 h2 => by rw [← h_step_hyp_49938 (AlgClosureLoc6 p) ψ] at h1 ⊢; rw [← h_step_hyp_47898 (AlgClosureLoc6 p) ψ] at h2; exact h_iff_hyp_58 h h1 h2⟩
    · rw [h_eq_hyp_2620]; exact h_step_hyp_30638 p ψ h_step_hyp_34440 h_lt_hyp_628
    · rw [h_eq_hyp_2620, ← h_step_hyp_49938 (AlgClosureLoc6 p) ψ, ← h_step_hyp_46412, ← h_step_hyp_46412]
      have e := coeff_sum_mem_of_nat_deg_lem_24 ψ A h_mem_hyp_2284 (2 * N) (z 0) (z 2) h_tendsto_hyp_114
      rw [← h_eq_hyp_6942] at e
      intro h0
      apply h_det_eq_hyp_20
      rw [e, h0, mul_zero]
    · intro q
      rw [mvpoly_poly_eq_lem_232 a N (𝓞 F) (WittVector p (AlgClosureLoc6 p)) σ ArtinGaloisNs1534 m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← mvpoly_poly_eq_lem_2266, hrel q, map_zero]

end Arithmetic2.IntegralPoints.AllDegrees
