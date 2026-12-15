import Proofs.CombinatoricsGraph.CoreArithmeticNs2066SumMem376
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

def IsLogPrimeSumExistsPred : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ}
        (S : CoreArithmeticNs1672 d n),
    A.ConvexMeasureReductionNs2 y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.matrixLinearDef_434 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).nu_2 (m • (k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 (0, 1)))
            ((A.pl ℓ).nu_2 (m • (k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 (0, 1)).matrix_linear_eq_lem_3254 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem witt_subspace_le_lem_312 {L : Type} [CoreArithmeticExtendNs4 L] (v : Place L) (x₀ x₁ z : FilteredRingGrading L)
    (m : ℝ≥0) (X c : ℝ) (h_step_hyp_40824 : norm_integral_eq_of_measurable_lem x₀.matrix_linear_eq_lem_3254 = X) (hX₁ : norm_integral_eq_of_measurable_lem x₁.matrix_linear_eq_lem_3254 = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.nu_2 (m • z))) :
    dist (v.nu_2 (m • x₀)) (v.nu_2 (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := h_step_hyp_40824 ▸ convex_measure_eq_zero_lem_728 _
  have hm : (0 : ℝ) ≤ m := m.2
  have sum_ne_zero_of_abs_lem : dist (v.nu_2 (m • x₀)) (v.nu_2 (m • z)) ≤ 2 * m := by
    refine (v.abs_eq_zero_lem_218 _ _).1.trans ?_
    rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have h : dist x₀.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ 2 :=
      (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.nu_2 (m • x₀)) Chain2.o = m * X := by
    rw [v.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_40824]
  have ho : dist (v.nu_2 (m • z)) Chain2.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.nu_2 (m • z)) (v.nu_2 (m • x₀)) Chain2.o,
      dist_comm (v.nu_2 (m • z)) (v.nu_2 (m • x₀))]
  have convexMeasureDef_398 := (v.convex_measure_eq_zero_lem_526 (m • x₁) (m • z)).2 _ (v.abs_eq_zero_lem_218 (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.nu_2 (m • z)) = m * v.b x₁ (v.nu_2 (m • z)) := by
    simpa [FilteredRingGrading.convex_measure_eq_lem_2798] using v.convex_measure_eq_lem_1024 m 0 x₁ (v.nu_2 (m • z))
  rw [bs, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hX₁] at convexMeasureDef_398
  have sq : dist (v.nu_2 (m • z)) Chain2.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.nu_2 (m • z)) (v.nu_2 (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.nu_2 (m • x₀)) (v.nu_2 (m • z)) (v.nu_2 (m • x₁))]

theorem witt_subspace_lt_lem_134 : IsLogPrimeSumExistsPred := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.MatrixLinearNs106 (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have h_eq_hyp_9014 := matrix_linear_eq_lem_874 F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.finrank_lt_lem_104.convex_measure_eq_lem_1400 F.convexMeasureDef_222 (by simpa [primeDef] using h_eq_hyp_9014)
  have h_eq_hyp_1778 : F.convexMeasureDef_222.PolynomialRingsNs1248 = k * ρ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.witt_subspace_eq_lem_1032]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.convexMeasureDef_222.z v) = d.D y := fun v => by
      rw [F.prop_fld_1264]; exact d.convex_measure_eq_lem_2552 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_eq_hyp_1778,
      F.convex_measure_eq_lem_4866, MatrixLinearNs2816.matrixLinearDef_434]
    push_cast
    ring
  dsimp only
  obtain ⟨h_ne_hyp_48, val_fld_3274, -, -⟩ := combinatorics_graph_eq_lem_524 F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, abelianHeightsDef_16, -, mvpoly_poly_tot_deg_le_lem_236, IsPolynomialRingsIffPred36⟩ := CoreArithmeticNs1618.artin_galois_ne_zero_lem_280 d h_ne_hyp_48 ((k : ℝ≥0)⁻¹)
  have h_step_hyp_39540 : ConvexMeasureNs2026.ConvexMeasureNs836 z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := IsPolynomialRingsIffPred36 _ val_fld_3274
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [primeDef] using matrix_linear_eq_lem_874 F _ (adm u u.cast_nonneg)) abelianHeightsDef_16 h_step_hyp_39540
  have matrix_linear_le_lem_368 := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass F.convexMeasureDef_222.toData2 hk 1 (by simp) (by simpa [primeDef] using h_eq_hyp_9014) k (by simp)
    (by positivity) z (ρ + 1) h_step_hyp_39540
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at matrix_linear_le_lem_368
  have short := FilteredRingGrading.abs_le_lem_1176 (A.pl ℓ).convex_measure_eq_lem_1214 z ((k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 (0, 1))
  rw [FilteredRingGrading.abs_eq_lem_792] at short
  have e₀ : F.IsAbsExistsPred8 (0, 1) = F.convexMeasureDef_222.convex_measure_eq_lem_120 (0, 1) := by
    simp only [MatrixLinearNs2816.IsAbsExistsPred8, primeDef, Int.cast_zero, Int.cast_one]
  have e₁ : F.IsAbsExistsPred8 ((u : ℤ), 1) = F.convexMeasureDef_222.convex_measure_eq_lem_120 (((u : ℤ) : ℚ), 1) := by
    simp only [MatrixLinearNs2816.IsAbsExistsPred8, primeDef, Int.cast_one]
  rw [← e₀] at matrix_linear_le_lem_368
  set X := norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 (0, 1)).matrix_linear_eq_lem_3254 with hX
  have h_step_hyp_40824 : 0 ≤ X := convex_measure_eq_zero_lem_728 _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.convexMeasureDef_222.h A.mass).matrixDef_630 1 z (ρ + 1) - z.integrable_integral_eq_of_tendsto_lem * ∑ v, (F.convexMeasureDef_222.z v).integrable_integral_eq_of_tendsto_lem := by
    nlinarith [matrix_linear_le_lem_368, mul_le_mul_of_nonneg_right (short.trans mvpoly_poly_tot_deg_le_lem_236) h_step_hyp_40824]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 ((u : ℤ), 1)) ((A.pl ℓ).nu_2 (m • z)) := by
    have h := (A.pl ℓ).convex_measure_eq_lem_1024 (k : ℝ≥0)⁻¹ 0 (F.IsAbsExistsPred8 ((u : ℤ), 1)) ((A.pl ℓ).nu_2 (m • z))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have h_step_hyp_27792 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 (0, 1)).matrix_linear_eq_lem_3254 = X / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 ((u : ℤ), 1)).matrix_linear_eq_lem_3254 = X / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884,
      combinatorics_graph_le_lem_3082 F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (witt_subspace_le_lem_312 (A.pl ℓ) _ _ z m _ _ h_step_hyp_27792 hX₁ mvpoly_poly_tot_deg_le_lem_236 hb).trans (le_of_eq ?_)
  congr 2
  ring

end ExplicitBounds.CoreArithmeticNs2066
