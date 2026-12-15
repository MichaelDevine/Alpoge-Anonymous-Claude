module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1372
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs2970

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {Dg : ConvexMeasureNs90 W}

theorem convex_measure_le_lem_3832 (PolynomialRingsNs2078 : WittSubspaceNs1120 Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (h_le_hyp_520 : (ϱ : ℝ) ≤ S) {F f : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) {V : towerBound → Δ}
    (hV : Loc V) (hf : IsConvexMeasureEqPred184 f V) (diff_on_diff_exists_lem_8 : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : card_abs_prod_le_lem (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, ConvexMeasureConeNs2 V y₀ ∧ dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with h_log_height_sum_hyp_2
  have h_lt_hyp_1466 : 0 < J := by positivity
  have matrix_eq_zero_lem_168 : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact diff_on_diff_exists_lem_8.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have h_step_hyp_41426 : IsConvexMeasureLePred118 0 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A) fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E :=
    PlacedTensorLiouville.MatrixLinearNs370.val_iff_lem.1 (AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 PolynomialRingsNs2078 hA h_lt_hyp_82)
  have h_step_hyp_37366 : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [h_step_hyp_37366, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have h_step_hyp_47996 := ConvexMeasureNs506.convex_measure_le_lem_4018 (s := ⟨J, 0⟩) matrix_eq_zero_lem_168 hl (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 PolynomialRingsNs2078 hA).eqv h_step_hyp_41426 hF hV hf hpr hτ
  refine ⟨absDef_484 V (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F), ConvexMeasureNs506.convex_measure_le_lem_1530 V _, h_step_hyp_47996.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have polynomial_rings_lt_lem_106 : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have h_step_hyp_27254 := AnalyticZeroFree.abs_le_lem_1040 ha0 polynomial_rings_lt_lem_106
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) polynomial_rings_lt_lem_106 (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h_le_hyp_4674 : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have h_le_hyp_8318 : ConvexMeasureNs506.ackermannBound ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold ConvexMeasureNs506.ackermannBound
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have h_lt_hyp_1714 : (0 : ℝ) ≤ ϱ := ϱ.2
  have core_arithmetic_exists_lem_630 : 2 * 0 + 4 * (ϱ : ℝ) * ConvexMeasureNs506.ackermannBound ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul h_le_hyp_520 h_le_hyp_8318 (ConvexMeasureNs506.sqrt_le_lem_72 _) hS0.le
    nlinarith
  refine core_arithmetic_exists_lem_630.trans ?_
  rw [h_log_height_sum_hyp_2, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have h_coprime_hyp_30 : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one h_coprime_hyp_30]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs2970
