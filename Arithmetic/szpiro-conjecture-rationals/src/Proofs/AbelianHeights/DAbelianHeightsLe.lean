import Proofs.WittSubspace.DMvpolyPolyDiscr

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial

def IsAbelianHeightsLePred62 (cm matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + matrix_linear_prop_of_prime_lem_26 a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem mvpoly_poly_log_height_le_lem_14 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abelian_heights_le_of_mvpoly_poly_lem_24 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP_2 P :=
  Finset.sum_nonneg fun _ _ => mvpoly_poly_log_height_le_lem_14 _

private theorem discr_log_abs_le_lem_10 (G : (ArtinGaloisNs1316 F)[X]) : 0 ≤ suppCoeffSumDef G :=
  Finset.sum_nonneg fun _ _ => abelian_heights_le_of_mvpoly_poly_lem_24 _

private theorem discr_log_abs_le_lem_50 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem discr_log_abs_le_lem_48 (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) :
    1 + Real.log |(discr F : ℝ)| ≤ mvpolyPolyDiscrDef G α β lam := by
  unfold mvpolyPolyDiscrDef
  linarith [discr_log_abs_le_lem_10 G, mvpoly_poly_log_height_le_lem_14 α, mvpoly_poly_log_height_le_lem_14 β, abelian_heights_le_of_mvpoly_poly_lem_24 lam]

end

theorem abelian_heights_prop_lem_496 {cm matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyFinrankExistsPred46 cm) (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) :
    CombinatoricsGraphShiftNs (IsAbelianHeightsLePred62 cm matrix_linear_prop_of_prime_lem_26) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have h_step_hyp_61424 := discr_log_abs_le_lem_48 G α β lam
  have hL := discr_log_abs_le_lem_50 F
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨core_arithmetic_eq_lem_3242, by linarith, h_step_hyp_61424, ?_⟩
  have abs_eq_lem_1044 : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have h_le_hyp_2628 : (0 : ℝ) ≤ matrix_linear_prop_of_prime_lem_26 a N d := Nat.cast_nonneg _
  have hc1 : ((IsAbelianHeightsLePred62 cm matrix_linear_prop_of_prime_lem_26 a N d : ℕ) : ℝ) = cm a N d + matrix_linear_prop_of_prime_lem_26 a N d * (cm a N d + 1) := by
    unfold IsAbelianHeightsLePred62
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with h_step_hyp_47216 |
    ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, s', t', h_step_hyp_46990, h_mem_hyp_750, polyCoeffSumDef_2, h_step_hyp_51656, h_step_hyp_44044, polynomial_rings_eq_lem_148, matrix_linear_le_lem_662, h1t, witt_subspace_prop_of_mvpoly_poly_lem_138, hlo, mvpoly_poly_ideal_exists_lem_42, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg h_le_hyp_2628 (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ mvpolyPolyDiscrDef G α β lam)]
  right
  generalize mvpolyPolyDiscrDef G α β lam = abelianHeightsDef_156 at *
  have h_norm_lt_hyp_42 : 0 ≤ abelianHeightsDef_156 := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * abelianHeightsDef_156 := mul_nonneg abs_eq_lem_1044 h_norm_lt_hyp_42
  obtain ⟨m0, z, h_step_hyp_45502, hm0, hz, h_step_hyp_56588, h_eq_hyp_8056, h_le_hyp_4620, h_step_hyp_21172, hxz⟩ :=
    hq a N d F hd ArtinGaloisNs1534 s' t' _ hΛ hD.a1 hD.N2 h_step_hyp_46990 polyCoeffSumDef_2 matrix_linear_le_lem_662 h1t witt_subspace_prop_of_mvpoly_poly_lem_138 hw
  have hK : ((IsAbelianHeightsLePred62 cm matrix_linear_prop_of_prime_lem_26 a N d : ℕ) : ℝ) * abelianHeightsDef_156 = cm a N d * abelianHeightsDef_156 + matrix_linear_prop_of_prime_lem_26 a N d * (cm a N d + 1) * abelianHeightsDef_156 := by
    rw [hc1]
    ring
  have hQ : (matrix_linear_prop_of_prime_lem_26 a N d : ℝ) * (1 + cm a N d * abelianHeightsDef_156 + Real.log |(discr F : ℝ)|) ≤ matrix_linear_prop_of_prime_lem_26 a N d * (cm a N d + 1) * abelianHeightsDef_156 := by
    have h : 1 + cm a N d * abelianHeightsDef_156 + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * abelianHeightsDef_156 := by linarith
    calc (matrix_linear_prop_of_prime_lem_26 a N d : ℝ) * (1 + cm a N d * abelianHeightsDef_156 + Real.log |(discr F : ℝ)|) ≤ matrix_linear_prop_of_prime_lem_26 a N d * ((cm a N d + 1) * abelianHeightsDef_156) :=
          mul_le_mul_of_nonneg_left h h_le_hyp_2628
      _ = matrix_linear_prop_of_prime_lem_26 a N d * (cm a N d + 1) * abelianHeightsDef_156 := by ring
  have h_ne_zero_hyp_604 : 0 ≤ (matrix_linear_prop_of_prime_lem_26 a N d : ℝ) * (cm a N d + 1) * abelianHeightsDef_156 := mul_nonneg (mul_nonneg h_le_hyp_2628 (by linarith)) h_norm_lt_hyp_42
  have h_le_hyp_5658 : (cm a N d : ℝ) * abelianHeightsDef_156 ≤ ((IsAbelianHeightsLePred62 cm matrix_linear_prop_of_prime_lem_26 a N d : ℕ) : ℝ) * abelianHeightsDef_156 := by linarith
  have h_ne_zero_hyp_738 : (matrix_linear_prop_of_prime_lem_26 a N d : ℝ) * (1 + cm a N d * abelianHeightsDef_156 + Real.log |(discr F : ℝ)|) ≤
      ((IsAbelianHeightsLePred62 cm matrix_linear_prop_of_prime_lem_26 a N d : ℕ) : ℝ) * abelianHeightsDef_156 := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, m0, z, h_step_hyp_46990, h_mem_hyp_750, fun i m => (polyCoeffSumDef_2 i m).trans h_le_hyp_5658, h_step_hyp_51656.trans h_le_hyp_5658, h_step_hyp_44044.trans h_le_hyp_5658,
    fun m => (polynomial_rings_eq_lem_148 m).trans h_le_hyp_5658, hm0.trans h_ne_zero_hyp_738, fun i => ⟨(h_step_hyp_45502 i).1, fun m => ((h_step_hyp_45502 i).2.1 m).trans h_ne_zero_hyp_738, (h_step_hyp_45502 i).2.2⟩,
    fun l => ?_, ?_, ?_, h_le_hyp_4620, h_step_hyp_21172, matrix_linear_le_lem_662, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ core_arithmetic_exists_lem_828) h_step_hyp_56588
    linarith
  · refine h_eq_hyp_8056.trans (mul_le_mul_of_nonneg_left ?_ core_arithmetic_exists_lem_828)
    linarith

end Arithmetic2.D
