import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.WittSubspaceNs528
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem polynomial_rings_eq_lem_2166 {L : Type} [CoreArithmeticExtendNs4 L] (v : Place L) (x0 x1 z : FilteredRingGrading L) (m : ℝ≥0) (X c : ℝ)
    (h_step_hyp_61424 : norm_integral_eq_of_measurable_lem x0.matrix_linear_eq_lem_3254 = X) (hX1 : norm_integral_eq_of_measurable_lem x1.matrix_linear_eq_lem_3254 = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.nu_2 (m • z))) :
    dist (v.nu_2 (m • x0)) (v.nu_2 (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have MatrixLinearNs766 : 0 ≤ X := h_step_hyp_61424 ▸ convex_measure_eq_zero_lem_728 _
  have m0 : (0 : ℝ) ≤ m := m.2
  have sum_ne_zero_of_abs_lem : dist (v.nu_2 (m • x0)) (v.nu_2 (m • z)) ≤ 2 * m := by
    refine (v.abs_eq_zero_lem_218 _ _).1.trans ?_
    rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have h : dist x0.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ 2 := (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.nu_2 (m • x0)) Chain2.o = m * X := by
    rw [v.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_61424]
  have ho : dist (v.nu_2 (m • z)) Chain2.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.nu_2 (m • z)) (v.nu_2 (m • x0)) Chain2.o,
        dist_comm (v.nu_2 (m • z)) (v.nu_2 (m • x0))]
  have hvol := (v.abs_eq_zero_lem_218 (m • z) (m • z)).2.1
  have convexMeasureDef_398 := (v.convex_measure_eq_zero_lem_526 (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.nu_2 (m • z)) = m * v.b x1 (v.nu_2 (m • z)) := by
    have h := v.convex_measure_eq_lem_1024 m 0 x1 (v.nu_2 (m • z))
    rwa [FilteredRingGrading.convex_measure_eq_lem_2798] at h
  rw [bs, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hX1] at convexMeasureDef_398
  have d0 := dist_nonneg (x := v.nu_2 (m • z)) (y := Chain2.o)
  have sq : dist (v.nu_2 (m • z)) Chain2.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.nu_2 (m • z)) (v.nu_2 (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.nu_2 (m • x0)) (v.nu_2 (m • z)) (v.nu_2 (m • x1))]

theorem witt_subspace_lt_lem_182 (zmodZmodDef_144 : IsWittSubspaceEqPred1260) (cardDef_78 : CoreArithmeticNs714) (h_step_hyp_3060 : IsWittSubspaceEqPred1072) : WittSubspaceNs528 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have matrix_linear_eq_lem_3778 : F.ConvexMeasureSitesNs2 (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_step_hyp_21498 := zmodZmodDef_144 F (0, 1) matrix_linear_eq_lem_3778
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.convex_measure_eq_lem_1400 F.E (by simpa [primeDef] using h_step_hyp_21498)
  have h_eq_hyp_1778 : F.E.PolynomialRingsNs1248 = k * ρ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.convexMeasureDef_462]; exact d.convex_measure_eq_lem_2552 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_eq_hyp_1778, F.convex_measure_eq_lem_4866,
        SchemesCurvesNs262.witt_subspace_eq_lem_40]
    push_cast
    ring
  dsimp only
  have h_step_hyp_21382 : F.ConvexMeasureSitesNs2 ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_eq_hyp_1732 := zmodZmodDef_144 F ((u : ℤ), 1) h_step_hyp_21382
  obtain ⟨matrix_log_supp_eq_lem, matrix_linear_eq_of_mvpoly_poly_lem_206, -, -⟩ := cardDef_78 F S (0, 1) hy matrix_linear_eq_lem_3778
  obtain ⟨z, abelianHeightsDef_16, -, mvpoly_poly_tot_deg_le_lem_236, IsPolynomialRingsIffPred36⟩ := CoreArithmeticNs1618.artin_galois_ne_zero_lem_280 d matrix_log_supp_eq_lem ((k : ℝ≥0)⁻¹)
  have h_step_hyp_39540 : ConvexMeasureNs2026.ConvexMeasureNs836 z (ρ + 1) := by
    have h := IsPolynomialRingsIffPred36 _ matrix_linear_eq_of_mvpoly_poly_lem_206
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [primeDef] using h_eq_hyp_1732) abelianHeightsDef_16 h_step_hyp_39540
  have matrix_linear_le_lem_368 := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass F.E.toData2 hk 1 (by simp) (by simpa [primeDef] using h_step_hyp_21498) k (by simp)
      (by positivity) z (ρ + 1) h_step_hyp_39540
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at matrix_linear_le_lem_368
  have short := FilteredRingGrading.abs_le_lem_1176 (A.pl ℓ).convex_measure_eq_lem_1214 z ((k : ℝ≥0)⁻¹ • F.E.convex_measure_eq_lem_120 (0, 1))
  rw [FilteredRingGrading.abs_eq_lem_792] at short
  have e0 : F.convex_measure_eq_lem_120 (0, 1) = F.E.convex_measure_eq_lem_120 (0, 1) := by
    simp only [SchemesCurvesNs262.convex_measure_eq_lem_120, primeDef, Int.cast_zero, Int.cast_one]
  have e1 : F.convex_measure_eq_lem_120 ((u : ℤ), 1) = F.E.convex_measure_eq_lem_120 (((u : ℤ) : ℚ), 1) := by
    simp only [SchemesCurvesNs262.convex_measure_eq_lem_120, primeDef, Int.cast_one]
  have h_step_hyp_31694 : dist z ((k : ℝ≥0)⁻¹ • F.E.convex_measure_eq_lem_120 (0, 1)) ≤ 2 := by rw [← e0]; exact mvpoly_poly_tot_deg_le_lem_236
  have IsPolynomialRingsExistsPred146 : 0 ≤ norm_integral_eq_of_measurable_lem (F.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have hQ : norm_integral_eq_of_measurable_lem (F.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ^ 2 / k - 2 * norm_integral_eq_of_measurable_lem (F.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ≤
      (F.E.h A.mass).matrixDef_630 1 z (ρ + 1) - z.integrable_integral_eq_of_tendsto_lem * ∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem := by
    nlinarith [matrix_linear_le_lem_368, mul_le_mul_of_nonneg_right (short.trans h_step_hyp_31694) IsPolynomialRingsExistsPred146]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) ^ 2 - 2 * (norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 ((u : ℤ), 1))
          ((A.pl ℓ).nu_2 (m • z)) := by
    have h := (A.pl ℓ).convex_measure_eq_lem_1024 (k : ℝ≥0)⁻¹ 0 (F.convex_measure_eq_lem_120 ((u : ℤ), 1)) ((A.pl ℓ).nu_2 (m • z))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (norm_integral_eq_of_measurable_lem (F.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ^ 2 / k - 2 * norm_integral_eq_of_measurable_lem (F.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.convex_measure_eq_lem_120 (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).nu_2 (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_step_hyp_61424 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 ((u : ℤ), 1)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_3060 F _ _ h_step_hyp_21382 matrix_linear_eq_lem_3778, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (polynomial_rings_eq_lem_2166 (A.pl ℓ) _ _ z m _ _ h_step_hyp_61424 hX1 mvpoly_poly_tot_deg_le_lem_236 hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem witt_subspace_eq_lem_3496 : IsCoreArithmeticEqPred278 := fun _ _ _ zmodZmodDef_144 cardDef_78 h_step_hyp_3060 => witt_subspace_lt_lem_182 zmodZmodDef_144 cardDef_78 h_step_hyp_3060

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.WittSubspaceNs528
