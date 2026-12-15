import Proofs.CoreArithmetic.IntegralPointsCoreArithmeticLe
import Proofs.MatrixLinear.DDerivativeMvpolyPolyDeriv
import Proofs.MatrixLinear.DMatrixCoeffEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial PlacedTensorLiouville
open D (polynomialRingsDef_92)
open WittSubspaceNs70 (logHeightFinrankDef_2)

section
variable {F : Type} [Field F] [NumberField F]

theorem core_arithmetic_le_of_deriv_lem (hS : PolynomialRingsNs338) (hR : AbelianHeightsNs158) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {ArtinGaloisNs1534 : (𝓞 F)[X][X]}
    (hG : WittSubspaceNs8 a N ArtinGaloisNs1534) {Λ : ℝ} (hΛ : AbelianHeightsNs314 ArtinGaloisNs1534 Λ) (h_eq_hyp_2136 : (N : ℝ) ≤ Λ) (coeff_ne_zero_of_val_lem : norm_integral_eq_of_measurable_lem (up ArtinGaloisNs1534) (derivative (up ArtinGaloisNs1534)) ≠ 0)
    {t : F} (ht : (norm_integral_eq_of_measurable_lem (up ArtinGaloisNs1534) (derivative (up ArtinGaloisNs1534))).eval t = 0) :
    AbcStatement.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + ArtinGaloisStruct12 a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans h_eq_hyp_2136
  have mvpoly_poly_coeff_eq_lem_106 : (norm_integral_eq_of_measurable_lem ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)).map (algebraMap (𝓞 F) F) = norm_integral_eq_of_measurable_lem (up ArtinGaloisNs1534) (derivative (up ArtinGaloisNs1534)) := by
    rw [derivative_map]
    exact D.matrix_linear_eq_lem_9520 (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative ArtinGaloisNs1534).coeff i = ArtinGaloisNs1534.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : AbelianHeightsNs314 (derivative ArtinGaloisNs1534) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.log_le_lem_252 ((ArtinGaloisNs1534.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.log_le_lem_1190 (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold logHeightFinrankDef_2 at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := ArtinGaloisNs1534) (by rw [hG.deg]; omega)]
      simp [logHeightFinrankDef_2, house, h0]
  obtain ⟨IsPolyCoeffNatDegLePred6, log_height_finrank_log_le_lem_8⟩ := hS a N F ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => coeff_ne_zero_of_val_lem (by rw [← mvpoly_poly_coeff_eq_lem_106, h, Polynomial.map_zero])) IsPolyCoeffNatDegLePred6 log_height_finrank_log_le_lem_8 (by rw [mvpoly_poly_coeff_eq_lem_106]; exact ht)

end

theorem core_arithmetic_le_lem_346 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d) :
    ArtinGaloisStruct12 a N 1 ≤ ArtinGaloisStruct12 a N d ∧ 0 ≤ ArtinGaloisStruct12 a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ ArtinGaloisStruct12 a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ ArtinGaloisStruct12 a N d ∧ 120 * (d : ℝ) ≤ ArtinGaloisStruct12 a N d ∧ (N : ℝ) ≤ ArtinGaloisStruct12 a N d ∧
      (matrixDef_200 a N : ℝ) + 1 ≤ ArtinGaloisStruct12 a N d ^ 2 ∧ ArtinGaloisStruct12 a N d ≤ (polynomialRingsDef_92 (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ ArtinGaloisStruct12 a N d := by
  obtain ⟨-, k₂, -, k₄, h_le_hyp_6352, -, h_step_hyp_29718, h_step_hyp_28790⟩ := core_arithmetic_le_lem_1454 ha hN core_arithmetic_eq_lem_3242
  have hBc : ArtinGaloisStruct12 a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold ArtinGaloisStruct12; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : ArtinGaloisStruct12 a N 1 ≤ ArtinGaloisStruct12 a N d := by
    unfold ArtinGaloisStruct12; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ ArtinGaloisStruct12 a N 1 := by unfold ArtinGaloisStruct12; positivity
  have val_fld_3706 : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ ArtinGaloisStruct12 a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold ArtinGaloisStruct12
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_le_hyp_1628 : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ ArtinGaloisStruct12 a N d := by
    refine le_trans ?_ hB1
    unfold ArtinGaloisStruct12
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_step_hyp_16512 : 120 * (d : ℝ) ≤ ArtinGaloisStruct12 a N d := by rw [hBc]; exact_mod_cast h_step_hyp_28790
  have hBN : (N : ℝ) ≤ ArtinGaloisStruct12 a N d := by rw [hBc]; exact_mod_cast h_step_hyp_29718
  have h_step_hyp_30772 : (matrixDef_200 a N : ℝ) + 1 ≤ ArtinGaloisStruct12 a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have h_sum_hyp_130 : ArtinGaloisStruct12 a N d ≤ (polynomialRingsDef_92 (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have h_step_hyp_33440 : 20 * ((max a d : ℕ) : ℝ) ≤ ArtinGaloisStruct12 a N d := by rw [hBc]; exact_mod_cast h_le_hyp_6352
  exact ⟨hB1, hB0, val_fld_3706, h_le_hyp_1628, h_step_hyp_16512, hBN, h_step_hyp_30772, h_sum_hyp_130, h_step_hyp_33440⟩

end Arithmetic2.IntegralPoints
