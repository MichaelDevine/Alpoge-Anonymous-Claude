import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_le_lem_2586 (A : MatrixLinearNs110) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ ConvexMeasureNs2062.rel S T ∧ ConvexMeasureNs2062.rel S T ≤ 1 := by
  have hm := (A.pl q).convex_measure_eq_lem_1214
  refine ⟨sub_nonneg.2 (ConvexMeasureNs2062.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (FilteredRingGrading.convex_measure_le_lem_4022 _)).trans ((FilteredRingGrading.convex_measure_le_lem_156 _).trans_eq hm)

private theorem core_arithmetic_le_lem_1580 (A : MatrixLinearNs110) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
  have hm := (A.pl q).convex_measure_eq_lem_1214
  have h₁ := FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)
  have h₂ : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T) ^ 2 ≤ 1 := (FilteredRingGrading.integral_eq_lem_300 T).trans_le ((FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 h₂)

private theorem core_arithmetic_le_lem_2626 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CoreArithmeticNs104 d n} (hK : K.CoreArithmeticNs1444) :
    4 + 2 * (K.coreArithmeticDef_1504 3 * K.J) + 2 * (K.coreArithmeticDef_1504 10 * K.J) + K.coreArithmeticDef_1504 10 * K.J +
      K.J * (2 * K.coreArithmeticDef_1504 60 + 1 + 2 * K.coreArithmeticDef_1504 10) + 2 * K.coreArithmeticDef_1504 4 * K.J ≤ K.coreArithmeticDef_1504 2 * K.J := by
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_eventually_lem_60
  have h_le_hyp_4054 := hK.core_arithmetic_le_lem_5704 (i := 60) (by norm_num)
  have a₁ := hK.core_arithmetic_le_lem_574 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.core_arithmetic_le_lem_574 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.core_arithmetic_le_lem_574 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.core_arithmetic_le_lem_574 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.coreArithmeticDef_1504 3 + 2 * K.coreArithmeticDef_1504 4 + 5 * K.coreArithmeticDef_1504 10 + 7 * K.coreArithmeticDef_1504 60 ≤ K.coreArithmeticDef_1504 2 := by
    linarith [hK.convex_measure_lt_lem_126 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans matrix_eq_zero_lem_168)
  have mvpoly_poly_tot_deg_le_lem_206 := mul_nonneg (sub_nonneg.2 h_le_hyp_4054) (zero_le_one.trans matrix_eq_zero_lem_168)
  nlinarith

theorem core_arithmetic_eq_lem_12644 : IsCoreArithmeticEqPred1858 := by
  intro core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_1808 val_fld_4764 val_fld_2834 lin_indep_eq_lem_20 val_fld_6156 val_fld_402 corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz h_step_hyp_2592 hω h_ne_hyp_346 hx hx' log_height_finrank_log_le_lem_8 h_det_hyp_6 h_eq_hyp_4572
  obtain ⟨p, h_step_hyp_43406, h_step_hyp_41320, h_step_hyp_58770⟩ := h_step_hyp_2592
  have h_lt_hyp_1466 : 0 ≤ K.J := hK.core_arithmetic_le_lem_4924.le
  obtain ⟨y', h_log_le_hyp_648, hsub⟩ := corner a hK hS V (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (fun β => hω _)
  have h_le_hyp_5496 : absDef_456 x ≤ K.Q := le_trans (Nat.le_add_right _ _) log_height_finrank_log_le_lem_8
  have h_le_hyp_10378 : absDef_456 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) log_height_finrank_log_le_lem_8
  have h_step_hyp_20798 := (val_fld_6156 a hK hS V x hx h_le_hyp_5496).1
  have h_eq_hyp_8676 := (val_fld_6156 a hK hS V x' hx' h_le_hyp_10378).1
  have hrep := (V.rep 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have h_eq_hyp_388 := val_fld_5506 K hK (MatrixLinearNs1586 dep)
  have h_eq_hyp_8322 := h_eq_hyp_388.mono a.F _ _ _ (K.coreArithmeticDef_1504 50) _ 10 _ (K.Q ^ 10) hrep (hK.convex_measure_le_lem_3740 (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.core_arithmetic_le_lem_702 10)
  have h_mem_hyp_3566 := h_step_hyp_41320 _ h_eq_hyp_8322
  have h_mem_hyp_3708 : ∀ T, MatrixLinearNs1182 d a.q a.Λ T + K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).matrix_linear_eq_lem_3254 -
      K.coreArithmeticDef_1504 10 * K.J ≤ MatrixLinearNs1182 d a.q p T := by
    intro T
    have hΛ := (core_arithmetic_prop_lem_3032.exact.matrix_linear_le_lem_2088 A d a.q a.Λ a.convex_measure_eq_lem_7024).1 T 1
    have hp := (core_arithmetic_prop_lem_3032.exact.matrix_linear_le_lem_2088 A d a.q p h_step_hyp_43406).1 T 1
    simp only [logPrimeDef_12, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := h_mem_hyp_3566.2 (FilteredRingGrading.propIndicator T)
    have hn := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_1580 A a.q T)
      (mul_nonneg (hK.convex_measure_lt_lem_126 10).le h_lt_hyp_1466)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      MatrixLinearNs1182 d a.q p T ≤ K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).matrix_linear_eq_lem_3254 + K.coreArithmeticDef_1504 3 * K.J := by
    rintro T (rfl | rfl)
    · exact val_fld_402 a hK hS V ω p (x ⊔ x') hω h_step_hyp_43406 h_step_hyp_41320 ⟨hx, hx'⟩ log_height_finrank_log_le_lem_8
    · exact val_fld_402 a hK hS V ω p (x ⊓ x') hω h_step_hyp_43406 h_step_hyp_41320 ⟨hx, hx'⟩ log_height_finrank_log_le_lem_8
  have h_eq_hyp_1312 := h_step_hyp_58770 z hz h_ne_hyp_346
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≤
      2 * K.coreArithmeticDef_1504 60 + 1 := by
    have h₁ := h_eq_hyp_388.mv a.F _ _ _ _ _ (a.mv z) a.val_fld_160.1 hrep
    have h₂ := h_eq_hyp_388.off _ (G.matrix_linear_exists_lem dep z a.F) _ _ _ 99 _ (a.prop_fld_1470 z hz) h₁
    have h₃ : K.CoreArithmeticNs3162 a.F (G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (a.mv z • V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
        (K.coreArithmeticDef_1504 60) 99 1 := by
      have := (val_fld_1808 K a.F z 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have sumDef_588 := (val_fld_4764 K hK a.F a.F a.IsMatrixLinearExistsPred640 1 a.val_fld_160 (fun α => (a.size α).2)
      (val_fld_5784 K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have h_le_hyp_11280 := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at h_le_hyp_11280
      omega
    have hd := val_fld_2834 K hK a.F _ _ _ _ _ _ 99 100 1 1 sumDef_588 h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_step_hyp_24042 := (V.coreArithmeticDef_804 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) γ).2
  have h_step_hyp_56646 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).step ((V.core_arithmetic_eq_of_matrix_lem_476 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ⟩ =
        (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).step ((V.core_arithmetic_eq_of_matrix_lem_476 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) γ : ℤ) : ℝ) := by
      simp only [CoreArithmeticLawsNs2.CoreArithmeticLawsNs8.val, a.convex_measure_eq_zero_lem_490]
      exact A.act.one Unit _
    rw [← e]
    exact h_eq_hyp_4572
  have hIB := lin_indep_eq_lem_20 d K.J ((V.core_arithmetic_eq_of_matrix_lem_476 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) γ : ℤ) : ℝ) (K.coreArithmeticDef_1504 3 * K.J)
    (K.coreArithmeticDef_1504 10 * K.J) (K.coreArithmeticDef_1504 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) y'
    (x.eval V.val) (x'.eval V.val) h_step_hyp_20798 h_eq_hyp_8676 h_step_hyp_43406 h_lt_hyp_1466 h_step_hyp_56646 (hsub _ h_det_hyp_6) heU h_mem_hyp_3708 h_eq_hyp_1312
  obtain ⟨hr0, hr1⟩ := core_arithmetic_le_lem_2586 A a.q (x.eval V.val) (x'.eval V.val)
  have h_eq_hyp_3550 : a.coreArithmeticDef_44 0 (x'.eval V.val) = MatrixLinearNs1182 d a.q a.Λ (x'.eval V.val) := by
    simp [CoreArithmeticLawsNs2.coreArithmeticDef_44, a.convex_measure_eq_zero_lem_490]
  have h_step_hyp_42100 : a.coreArithmeticDef_44 z (x.eval V.val) = MatrixLinearNs1182 d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.core_arithmetic_eq_of_matrix_lem_476 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) γ : ℤ) : ℝ) * ConvexMeasureNs2062.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * ConvexMeasureNs2062.rel (x.eval V.val) (x'.eval V.val) + 2 * K.coreArithmeticDef_1504 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_hyp_24042 h_lt_hyp_1466) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.convex_measure_lt_lem_126 4).le) h_lt_hyp_1466) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left h_log_le_hyp_648 (by norm_num : (0 : ℝ) ≤ 2))) h_lt_hyp_1466
  have hE := core_arithmetic_le_lem_2626 hK
  rw [h_eq_hyp_3550, h_step_hyp_42100]
  linarith

end Arithmetic2.E.CoreArithmeticNs3364
