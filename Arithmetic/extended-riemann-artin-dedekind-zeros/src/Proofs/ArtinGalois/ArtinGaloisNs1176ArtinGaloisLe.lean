module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564SumLe1366

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3450 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r F → ∀ h_eq_hyp_8074 : ℕ, cF ≤ h_eq_hyp_8074 → ∀ (K : ArtinGaloisStruct606 E m r F h_eq_hyp_8074) (j : Fin 2),
      sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1390 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm h_mem_hyp_2948 hmn hr h_lin_indep_hyp_70 hF h_eq_hyp_8074 _ K j
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hcR : k + 8 ≤ E.matrixDef_284 := hE.1
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_le_hyp_8046 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ val_fld_588 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hE.1))
  have hn : K.G.n = r := K.n_eq
  have core_arithmetic_le_lem_1142 : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have h_step_hyp_3440 : K.C.convex_measure_ne_zero_lem_166 (K.G.n - 0) = E.IsSubmoduleIffPred (F r) := by
    rw [Nat.sub_zero, K.prop_fld_2302 K.G.n le_rfl, hn]
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred (F r)) := by
    rw [← K.prop_fld_2302 r hrn]; exact K.core_arithmetic_prop_of_prime_lem_8 r hrn
  have h_dvd_hyp_212 : ConvexMeasureNs1540 E.w E.sc m (K.G.M 0) := (K.adm 0 core_arithmetic_le_lem_1142).2
  have h_le_hyp_6554 : MatrixLinearNs1134 (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) :=
    AnalyticZeroFree.Field.CoreArithmeticNs3528.core_arithmetic_le_lem_5482 K.G (Nat.zero_le _)
  set sumDef_200 := E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i)) (K.G.M i)
    (fun o => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M i) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 i o)) with hf
  have h_step_hyp_26672 : tensorLiouvilleDef_126 (artinGaloisDef_1390 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166) sumDef_200 ≤
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1390 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0)
        (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω))) := by
    simp only [SchemesCurvesNs564.core_arithmetic_le_lem_14]
    exact ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072.artin_galois_le_lem_3468 E.S _ _
  have prod_prop_lem : ∑ i ∈ Finset.range K.G.n, tensorLiouvilleDef_126 (f i) sumDef_200 ≤ tensorLiouvilleDef_126 (artinGaloisDef_1390 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166) sumDef_200 :=
    ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1318.sum_le_lem_1366 _ _ _
  have core_arithmetic_eq_zero_lem_46 : sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r)) - E.sc.e * E.sc.T ^ 2 ≤ tensorLiouvilleDef_126 (f 0) sumDef_200 := by
    have h := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ hc1 norm_le_lem_26 core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 h_dvd_hyp_212 h_le_hyp_6554
    have h_ne_zero_hyp_494 : f 0 = sumDef_200 := by simp only [hf, hy0, h_step_hyp_3440]
    rw [h_ne_zero_hyp_494]
    linarith [(abs_le.1 h).1]
  have h_inj_hyp_240 : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 (f (i + 1)) sumDef_200 := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ hc1 (K.core_arithmetic_prop_of_prime_lem_8 _ (Nat.sub_le _ _)) core_arithmetic_prop_lem_2528 (K.adm (i + 1) hi').2 h_dvd_hyp_212
      (AnalyticZeroFree.Field.CoreArithmeticNs3528.core_arithmetic_le_lem_5482 K.G hi'.le) h_le_hyp_6554
  have hsum : sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, tensorLiouvilleDef_126 (f i) sumDef_200 := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have h_eq_hyp_1972 := h_inj_hyp_240
    rw [hn'] at h_eq_hyp_1972 ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at h_eq_hyp_1972
    have hs := Finset.sum_le_sum h_eq_hyp_1972
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [core_arithmetic_eq_zero_lem_46]
  set t := E.sc.T with ht
  have h_le_hyp_5428 : (r : ℝ) ≤ t ^ 3 := h_lin_indep_hyp_70.trans (pow_le_pow_left₀ (by linarith) h_le_hyp_8046 3)
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have h_step_hyp_22378 : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have h_lt_hyp_1880 : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) h_le_hyp_8046 k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.artin_galois_le_lem_1846 (le_self_pow₀ val_fld_5822 (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul h_le_hyp_5428 (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact h_lt_hyp_1880
  linarith [h_step_hyp_26672, prod_prop_lem, hsum, h_step_hyp_22378]

end ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176

end
