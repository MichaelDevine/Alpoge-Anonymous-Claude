module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ConvexMeasure.ConvexMeasureNs1450ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1450SumDerivLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1450AbsLe1922Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs1450SumIntegral

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ConvexMeasureNs1008

open ConvexMeasureNs1450

theorem integral_eq_lem_6 (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem convex_measure_eq_lem_7464 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    integralDef_12 T F (t * I) = integralDef_42 T F t := by
  unfold integralDef_12 integralDef_42
  congr 1
  funext u
  ring_nf

theorem convex_measure_eq_lem_912 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    integralDef_12 T F (-(t * I)) = starRingEnd ℂ (integralDef_42 T F t) := by
  unfold integralDef_12 integralDef_42
  rw [← integral_eq_lem_6]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem convex_measure_prop_of_sum_lem_46 (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, sumDef_638 T F σ z =
      (∑ τ : G, integralDef_12 T (F τ) z) * ∑ τ : G, integralDef_12 T (F τ) (-z) := by
  unfold sumDef_638
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem norm_sum_eq_lem_6 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, sumDef_638 T F σ (t * I) = ((‖∑ τ : G, integralDef_42 T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [convex_measure_prop_of_sum_lem_46]
  simp only [convex_measure_eq_lem_7464, convex_measure_eq_lem_912, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem convex_measure_eq_of_sum_lem_8 (D : ConvexMeasureNs50 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * sumDef_638 T F σ (t * I) = D.derivDef_2 T k F F t := by
  simp only [sumDef_638, ConvexMeasureNs50.derivDef_2, convex_measure_eq_lem_7464, convex_measure_eq_lem_912]

theorem convex_measure_eq_zero_lem_54 (D : ConvexMeasureNs50 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.derivDef_2 T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [ConvexMeasureNs50.derivDef_2, map_sum, map_mul, Complex.conj_conj, ← D.prop_fld_1464]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem exp_integral_eq_lem_6 (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    integralDef_12 T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold integralDef_12
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem sum_prop_of_deriv_card_lem (D : ConvexMeasureNs50 sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end ConvexMeasureNs1008

open ConvexMeasureNs1450 ConvexMeasureNs1008 in
theorem ConvexMeasureNs50.exp_card_norm_eq_lem (D : ConvexMeasureNs50 sh) (h_coeff_eq_hyp_48 : AnalyticZeroFree.ConvexMeasureNs2038 sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) :
    IsLogExpPrimeLtPred sh 0 T δ (expDef_22 F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, integralDef_42 T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.sumIntegralDef_8 T δ F := by
  have e1 := (has_sum_log_sum_eq_lem (δ := δ) hT hF sh).unique
    (has_sum_deriv_log_eq_lem D h_coeff_eq_hyp_48 hT hF)
  have h_step_hyp_59630 := fun σ => integrable_integral_eq_lem_8 hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at h_step_hyp_59630
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using convex_measure_eq_of_integrable_lem_20 D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have h_ne_zero_hyp_1758 : ∀ σ k, Integrable fun t : ℝ =>
      sumDef_638 T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := convex_measure_eq_of_integrable_lem_20 D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have h_step_hyp_49376 : Integrable fun t : ℝ => ∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => sum_prop_of_deriv_card_lem D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (h_step_hyp_59630 σ).1).div_const _) h_step_hyp_49376,
      integral_div, integral_finset_sum _ fun σ _ => (h_step_hyp_59630 σ).1]
  have matrix_linear_eq_lem_9940 := sum_prop_of_integral_lem D hT hδ hδ1 hF
  have matrix_linear_eq_lem_662 : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        sumDef_638 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        sumDef_638 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, sumDef_638 T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (h_step_hyp_59630 σ).2.2
  have matrix_linear_eq_lem_8308 : ∑ σ : G, ∫ t : ℝ, sumDef_638 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (h_step_hyp_59630 σ).2.1).symm
  have hC : (IsLogExpPrimeLtPred sh 0 T δ (expDef_22 F) : ℂ) =
      (∑ σ : G, sumDef_638 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, sumDef_638 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← matrix_linear_eq_lem_8308]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * matrix_linear_eq_lem_9940 +
      matrix_linear_eq_lem_662 / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, sumDef_638 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [convex_measure_prop_of_sum_lem_46, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [exp_integral_eq_lem_6, neg_mul]
    push_cast
    ring
  have h_integrable_hyp_58 : Integrable fun t : ℝ =>
      (∑ σ : G, sumDef_638 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (h_step_hyp_59630 σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, sumDef_638 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, integralDef_42 T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re h_integrable_hyp_58
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, norm_sum_eq_lem_6,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, integralDef_42 T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, integralDef_42 T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have witt_subspace_eq_zero_lem_174 : ∀ t : ℝ, (∑ σ : G, sumDef_638 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.derivDef_2 T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← convex_measure_eq_of_sum_lem_8, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.derivDef_2 T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (h_ne_zero_hyp_1758 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← convex_measure_eq_of_sum_lem_8, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have h_sum_integral_hyp : (∫ t : ℝ, ∑ σ : G, sumDef_638 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.sumIntegralDef_8 T δ F := by
    simp_rw [witt_subspace_eq_zero_lem_174]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold ConvexMeasureNs50.sumIntegralDef_8
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [ConvexMeasureNs50.mvpolyPolyIdealDef, Complex.mul_re, convex_measure_eq_zero_lem_54, zero_mul, sub_zero]
    ring
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hC
  rw [hres] at core_arithmetic_eq_of_has_deriv_lem_2
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at core_arithmetic_eq_of_has_deriv_lem_2
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h_sum_integral_hyp, hmid] at core_arithmetic_eq_of_has_deriv_lem_2
  exact core_arithmetic_eq_of_has_deriv_lem_2

end ArtinDedekindLSeries
