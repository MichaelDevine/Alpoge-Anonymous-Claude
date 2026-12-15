module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart2
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs1058MatrixLinearEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_1528 (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * sumDef_196 sc.n st - 2 * k * σ' * sumDef_172 e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨h_le_hyp_6934, hU⟩ := convex_measure_le_lem_3156 hS 1
  obtain ⟨artinGaloisDef_1328, hL⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1856.convex_measure_le_lem_334 hS 1
  refine ⟨h_le_hyp_6934 + artinGaloisDef_1328 + 20, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp
    h_step_hyp_60428 hlh Θ h_le_hyp_6188 hQ h_le_hyp_15186 h_mem_hyp_3552 J k ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 h_lt_hyp_468 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642 hΛ Z IsConvexMeasureExistsPred82 D h_eq_hyp_986 h_le_hyp_866 hDz p hp => ?_⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_11494 : (0 : ℝ) < σ' := by linarith
  have h_step_hyp_5378 : (0 : ℝ≥0) < σ' := by exact_mod_cast h_le_hyp_11494
  have h_le_hyp_7428 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have h_lt_hyp_202 : 0 ≤ hi := by linarith
  obtain ⟨h_le_hyp_2356, h_le_hyp_1174⟩ := ConvexMeasureNs1058.convex_measure_le_of_log_lem_10 (c := c) (by omega) hR h_mem_hyp_3552 h_le_hyp_15186
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, h_le_hyp_10414⟩ := card_le_lem_832 sc.n st hlo hsupp h_step_hyp_60428 h_closed_hyp_32.le_one
  have matrix_linear_eq_lem_5466 := card_le_lem_288 e sc.n st hlo h_lt_hyp_202 hsupp h_closed_hyp_32.le_one
  obtain ⟨hR1, h_le_hyp_668⟩ := h_le_hyp_866 ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have val_fld_3692 : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_le_hyp_11494]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have h_le_hyp_15430 : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have val_fld_5684 : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J (ν v) (h_step_hyp_12624 v) _ val_fld_3692).2 Z IsConvexMeasureExistsPred82
    have h := ConvexMeasureNs1058.core_arithmetic_le_lem_6688 h_step_hyp_5378 hx hxd
    rw [h_le_hyp_15430] at h
    exact h
  have h_step_hyp_7028 : ∀ v, (σ' • (z v).Y Z).integrable_integral_eq_of_tendsto_lem = 0 := fun v => by
    rw [FilteredRingGrading.integral_le_lem_12, (z v).mean Z IsConvexMeasureExistsPred82, mul_zero]
  set D' : ConvexMeasureNs2026.Data2 w.A.M k := PolynomialRingsNs52.injDef_34 hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [h_eq_hyp_986 v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', PolynomialRingsNs52.injDef_34, matrixDetDef_40, PolynomialRingsNs52.matrixDef_26, convexMeasureDef_306, matrixMatrixDef_262]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with h_step_hyp_47586
  have polynomial_rings_eq_lem_1442 : q0 ≠ 0 := by simp [h_step_hyp_47586]
  have h_step_hyp_17050 : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact val_fld_5684 v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 q0) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 q0) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0) ≤ ∑ v, dist (D.z v) (D'.z v) := ConvexMeasureNs2026.sum_le_lem_754 D D' hg q0 polynomial_rings_eq_lem_1442
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => h_step_hyp_17050 v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_abs_hyp_90 : |(D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0).integrable_integral_eq_of_tendsto_lem| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.sum_eq_lem_2154 polynomial_rings_eq_lem_1442]
    calc |∑ v, (D'.z v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(D'.z v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := FilteredRingGrading.abs_le_lem_2170 hm (D'.z v) (σ' • (z v).Y Z)
          rw [h_step_hyp_7028 v, sub_zero] at h
          have h2 := val_fld_5684 v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred ν (0, 1) := ⟨by simp, fun v => by simpa using h_lt_hyp_468 v⟩
  have h_mem_hyp_2336 := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 lo hi hsupp h_step_hyp_60428 hlh J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624
    σ' hσ1 h_le_hyp_11510 h_step_hyp_15642 hΛ R hR1 h_le_hyp_668 0 matrix_linear_exists_lem_288 (by norm_num; linarith [h_closed_hyp_32.convex_measure_eq_zero_lem_708]) Θ hQ Z IsConvexMeasureExistsPred82
  set a := norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (0, 1) σ' R z).Y Z) with h_step_hyp_7092
  have ha0 : 0 ≤ a := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_568 : (k : ℝ) ≠ 0 := core_arithmetic_exists_lem_758.ne'
  have h_step_hyp_22660 : (σ' : ℝ) ≠ 0 := h_le_hyp_11494.ne'
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0).matrix_linear_eq_lem_3254 = (k : ℝ) * σ' * a := by
    have hY : (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0).matrix_linear_eq_lem_3254 := rfl
    rw [h_step_hyp_7092, hY, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with h_step_hyp_21154
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt h_le_hyp_11494.le).symm
  have hs1 : 1 ≤ s := by rw [h_step_hyp_21154]; exact Real.one_le_sqrt.mpr h_step_hyp_16530
  have hs0 : 0 < s := by linarith
  have h_le_hyp_60 : a ^ 2 ≤ sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := h_mem_hyp_2336
  have h_le_hyp_14488 : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * sumDef_196 sc.n st - 2 * k * σ' * sumDef_172 e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left h_le_hyp_60 (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * sumDef_196 sc.n st - 2 * k * σ' * sumDef_172 e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have h_norm_lt_hyp_86 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 q0) := by
    rw [D.matrixLinearDef_38.convex_measure_eq_lem_5304 hp, D.matrixLinearDef_38.convex_measure_eq_lem_5304 polynomial_rings_eq_lem_1442]
  have hA : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0)
    rw [h_mem_hyp_3636] at h
    have h1 : (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0).integrable_integral_eq_of_tendsto_lem ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (h_abs_hyp_90.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply ConvexMeasureNs1058.core_arithmetic_le_lem_2638 (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.matrixLinearDef_38.convex_measure_eq_lem_120 q0) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0) 0
    have e1 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 q0) = dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 q0) 0 := rfl
    have e2 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0) = dist (D'.matrixLinearDef_38.convex_measure_eq_lem_120 q0) 0 := rfl
    have h_step_hyp_26376 : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left h_le_hyp_11494.le val_fld_2864 (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h_step_hyp_26376 core_arithmetic_exists_lem_758.le]
  have h_le_hyp_4022 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have val_fld_5668 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h_step_hyp_36098 : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := ConvexMeasureNs1058.convex_measure_prop_lem_202 h_le_hyp_7428 h_step_hyp_16530 hs0.le h_step_hyp_36098 val_fld_5822 hM1 hPl (Nat.cast_nonneg _) h_le_hyp_1174 (Nat.cast_nonneg _) h_le_hyp_2356 hc0
    h_le_hyp_4022 val_fld_5668 h_le_hyp_10414 matrix_linear_eq_lem_5466 h_lt_hyp_202 h_step_hyp_15642 ha0 h_le_hyp_14488
  have hfin := ConvexMeasureNs1058.convex_measure_prop_lem_1074 core_arithmetic_exists_lem_758.le hss hs1 val_fld_5822 hM1 hPl (Nat.cast_nonneg _) h_le_hyp_1174 (Nat.cast_nonneg _) h_le_hyp_2356 hc0 h_le_hyp_4022 val_fld_5668
    rfl (ConvexMeasureNs1058.convex_measure_le_lem_3082 (by omega) h_le_hyp_2356) (convex_measure_eq_zero_lem_728 _) hF hab h_le_hyp_14488
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h_le_hyp_11494, Real.rpow_one, h_step_hyp_21154,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966
