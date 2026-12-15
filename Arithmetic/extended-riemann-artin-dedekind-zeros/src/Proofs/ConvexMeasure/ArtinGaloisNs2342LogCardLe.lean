module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ConvexMeasure.ConvexMeasureNs294ConvexMeasureNot
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2342
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_le_lem {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Δ : Type} [Fintype Γ] {V : towerBound → Γ} (hV : MatrixLinearNs1134 V)
    {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z V) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  rw [convex_measure_eq_lem_5852 (hV.1.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82)]
  exact (log_card_sum_le_lem_82 hV.1 IsConvexMeasureExistsPred82).trans_eq hV.H

theorem sum_eq_lem_1196 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type}
    [∀ i, Fintype (Γ i)] {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) (y : ι → w.W.M.F)
    (hy : ∀ i, ConvexMeasureConeNs14 (y i)) (hf : ∀ i, ConvexMeasureConeNs2 (X i) (y i)) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ y) ^ 2 = ∑ i, norm_integral_eq_of_measurable_lem (y i) ^ 2 := by
  have h := ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX y y hy hy hf hf
  simpa only [convex_measure_eq_zero_lem_266] using h

theorem convex_measure_eq_lem_7566 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {Δ : Type} {Z : towerBound → Δ} {x : w.W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) :
    ConvexMeasureConeNs2 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem convex_measure_le_of_measurable_lem {g : CoreArithmeticNs2422} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.CoreArithmeticNs2604 a) (hm : ∀ k, Measurable (a k))
    (c : ℝ≥0) (h1 : ∀ k μ, c * a k μ ≤ 1) : (c : ℝ) ^ 2 * sumIntegralDef n a a ≤ n * (g.K * g.η) := by
  have hb : g.CoreArithmeticNs2604 (fun k μ => c * a k μ) :=
    ⟨fun k i hi μ hμ μ' hμ' => by simp only [ht.1 k i hi μ hμ μ' hμ'], fun k μ hμ => by simp [ht.2 k μ hμ]⟩
  have h := convex_measure_le_of_measurable_lem_44 (n := n) hb h1 (fun k => (hm k).const_mul c)
  have he : sumIntegralDef n (fun k μ => c * a k μ) (fun k μ => c * a k μ) = (c : ℝ) ^ 2 * sumIntegralDef n a a := by
    unfold sumIntegralDef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext μ
    push_cast
    ring
  linarith

theorem log_card_le_lem_196 (E : SchemesCurvesNs564 L) (hc : 4 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) {m q : ℕ} [NeZero q] {s : ℝ}
    (hs : 0 < s) {v : SchemesCurvesNs564.ConvexMeasureNs1294 L} (hon : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v)) (hm1 : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hAv : ∀ τ j k, (E.A : ℝ) * v τ j k ≤ s) (h_step_hyp_48522 : E.g.β ≤ s) (hq : ConvexMeasureNs1540 E.w E.sc m q)
    {X : towerBound → convexMeasureDef_696 E.w.D q} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 v) q X) ^ 2 ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z + 1) := by
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.convex_measure_ne_zero_lem_166 v) := ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hon⟩
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) (by omega) core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 hq hX
  rw [convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ E.A := (E.A).2
  have h_le_hyp_7728 : (E.g.K : ℝ) * E.g.η ≤ Real.log E.Z := (Real.le_log_iff_exp_le h_diff_hyp).2 E.exp_le_of_log_lem_10
  have h_step_hyp_9926 : (E.A : ℝ) ^ 2 * sumDef_634 m (E.convex_measure_ne_zero_lem_166 v) (E.convex_measure_ne_zero_lem_166 v) ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
    unfold sumDef_634
    rw [Finset.mul_sum]
    have hτ : ∀ τ : L ≃ₐ[ℚ] L, (E.A : ℝ) ^ 2 * sumIntegralDef m (E.convex_measure_ne_zero_lem_166 v τ) (E.convex_measure_ne_zero_lem_166 v τ) ≤
        s ^ 2 * (m * Real.log E.Z) := by
      intro τ
      set c : ℝ≥0 := E.A / s.toNNReal with h_step_hyp_53444
      have h_step_hyp_41694 : (c : ℝ) = E.A / s := by
        rw [h_step_hyp_53444, NNReal.coe_div, Real.coe_toNNReal _ hs.le]
      have hle : ∀ k μ, c * E.convex_measure_ne_zero_lem_166 v τ k μ ≤ 1 := by
        intro k μ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_step_hyp_41694, NNReal.coe_one, div_mul_eq_mul_div,
          div_le_one hs]
        by_cases hμ : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
        · obtain ⟨j, hj, h_log_height_le_hyp_6⟩ := hμ
          rw [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_eq_lem_5414 E v hj h_log_height_le_hyp_6]
          exact hAv τ j k
        · push_neg at hμ
          rw [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_eq_zero_lem_384 E v hμ]
          simp [hs.le]
      have hg := convex_measure_le_of_measurable_lem (n := m) (hon τ).2.1 (hon τ).1.1 c hle
      rw [h_step_hyp_41694, div_pow] at hg
      have det_eq_lem_132 : (0 : ℝ) < s ^ 2 := by positivity
      have h_nat_deg_hyp_70 : (m : ℝ) * (E.g.K * E.g.η) ≤ m * Real.log E.Z :=
        mul_le_mul_of_nonneg_left h_le_hyp_7728 (Nat.cast_nonneg _)
      have : (E.A : ℝ) ^ 2 * sumIntegralDef m (E.convex_measure_ne_zero_lem_166 v τ) (E.convex_measure_ne_zero_lem_166 v τ) ≤ s ^ 2 * (m * (E.g.K * E.g.η)) := by
        have := mul_le_mul_of_nonneg_left hg det_eq_lem_132.le
        rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ det_eq_lem_132.ne'] at this
        linarith
      linarith [mul_le_mul_of_nonneg_left h_nat_deg_hyp_70 det_eq_lem_132.le]
    calc ∑ τ, (E.A : ℝ) ^ 2 * sumIntegralDef m (E.convex_measure_ne_zero_lem_166 v τ) (E.convex_measure_ne_zero_lem_166 v τ)
        ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, s ^ 2 * (m * Real.log E.Z) := Finset.sum_le_sum fun τ _ => hτ τ
      _ = s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_sum_hyp_8 : (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ s ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have h_ne_zero_hyp_1696 : 0 ≤ E.g.β := E.g.val_fld_5168.le
    have hA : (E.A : ℝ) ≤ E.g.β * E.sc.T := by
      have : (E.A : ℝ) = max (E.g.β * E.Z) 0 := rfl
      rw [this]
      exact max_le (mul_le_mul_of_nonneg_left hZT h_ne_zero_hyp_1696) (by positivity)
    have val_fld_1524 : E.sc.T ^ 4 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hc
    have h_prime_mem_hyp_6 : (0 : ℝ) < E.sc.T ^ E.matrixDef_284 := by positivity
    have matrix_linear_eq_zero_lem_1192 : E.sc.e * E.sc.T ^ 4 ≤ 1 := by
      calc E.sc.e * E.sc.T ^ 4 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ E.matrixDef_284 :=
            mul_le_mul he val_fld_1524 (by positivity) (inv_nonneg.mpr h_prime_mem_hyp_6.le)
        _ = 1 := inv_mul_cancel₀ h_prime_mem_hyp_6.ne'
    have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
    calc (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ (E.g.β * E.sc.T) ^ 2 * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_ne_zero_hyp_1368 hA 2) (by positivity)
      _ = E.g.β ^ 2 * (E.sc.e * E.sc.T ^ 4) := by ring
      _ ≤ E.g.β ^ 2 * 1 := mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_1192 (by positivity)
      _ ≤ s ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ h_ne_zero_hyp_1696 h_step_hyp_48522 2
  rw [convex_measure_eq_lem_6884, mul_pow]
  have hA2 : (0 : ℝ) ≤ (E.A : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h_eq_hyp_8490 hA2
  nlinarith [this, h_step_hyp_9926, h_sum_hyp_8]

theorem convex_measure_le_lem_1508 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_le_lem_3988 x y
  have hi := (abs_le.mp (abs_le_lem_606 x y)).2
  nlinarith [convex_measure_eq_zero_lem_728 (x ⊞₂ y), convex_measure_eq_zero_lem_728 x, convex_measure_eq_zero_lem_728 y]

end ArtinDedekindLSeries.ArtinGaloisNs2342

end
