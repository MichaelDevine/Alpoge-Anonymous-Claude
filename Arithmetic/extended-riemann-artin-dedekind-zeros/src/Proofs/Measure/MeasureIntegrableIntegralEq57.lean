module

public import Proofs.Measure.MeasurableMeasureIntegral70
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Measure.MeasureIntegralPrimeEqZero2
public import Proofs.Measure.MeasurableMeasureIntegrable136
public import Proofs.Measure.MeasureIntegrableIntegralLe54
public import Proofs.Measure.MeasureIntegrableIntegral65

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace MeasureIntegrableNs18

open AuxNs4591

theorem integral_complex_eq_lem (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem aux_eq_lem_16089 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    integralComplexDef_5 T F (t * I) = integralComplexDef_11 T F t := by
  unfold integralComplexDef_5 integralComplexDef_11
  congr 1
  funext u
  ring_nf

theorem complex_eq_lem_98 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    integralComplexDef_5 T F (-(t * I)) = starRingEnd ℂ (integralComplexDef_11 T F t) := by
  unfold integralComplexDef_5 integralComplexDef_11
  rw [← integral_complex_eq_lem]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem sum_of_complex_lem_23 (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, complexSumDef_76 T F σ z =
      (∑ τ : G, integralComplexDef_5 T (F τ) z) * ∑ τ : G, integralComplexDef_5 T (F τ) (-z) := by
  unfold complexSumDef_76
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem complex_norm_eq_lem_14 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, complexSumDef_76 T F σ (t * I) = ((‖∑ τ : G, integralComplexDef_11 T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_of_complex_lem_23]
  simp only [aux_eq_lem_16089, complex_eq_lem_98, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem sum_eq_lem_437 (D : AuxNs208 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * complexSumDef_76 T F σ (t * I) = D.aux_sym_71 T k F F t := by
  simp only [complexSumDef_76, AuxNs208.aux_sym_71, aux_eq_lem_16089, complex_eq_lem_98]

theorem aux_eq_zero_lem_101 (D : AuxNs208 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.aux_sym_71 T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [AuxNs208.aux_sym_71, map_sum, map_mul, Complex.conj_conj, ← D.complex_fld_9]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem integral_complex_eq_lem_5 (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    integralComplexDef_5 T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold integralComplexDef_5
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem complex_deriv_lem_66 (D : AuxNs208 sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end MeasureIntegrableNs18

open AuxNs4591 MeasureIntegrableNs18 in
theorem AuxNs208.integral_norm_lem_4 (D : AuxNs208 sh) (h_step_45126 : aux_sym_9833.AuxNs6334 sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) :
    integralPrimeExpDef sh 0 T δ (expDef_29 F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, integralComplexDef_11 T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.integralSumDef_2 T δ F := by
  have e1 := (complex_log_lem_9 (δ := δ) hT hF sh).unique
    (integral_complex_lem_15 D h_step_45126 hT hF)
  have h_step_52772 := fun σ => integrable_integral_lem hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at h_step_52772
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using integrable_lem_75 D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have h_step_47151 : ∀ σ k, Integrable fun t : ℝ =>
      complexSumDef_76 T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := integrable_lem_75 D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have h_step_43708 : Integrable fun t : ℝ => ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => complex_deriv_lem_66 D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (h_step_52772 σ).1).div_const _) h_step_43708,
      integral_div, integral_finset_sum _ fun σ _ => (h_step_52772 σ).1]
  have aux_sym_7858 := integral_sum_lem_2 D hT hδ hδ1 hF
  have aux_sym_755 : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        complexSumDef_76 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, complexSumDef_76 T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (h_step_52772 σ).2.2
  have aux_sym_6595 : ∑ σ : G, ∫ t : ℝ, complexSumDef_76 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (h_step_52772 σ).2.1).symm
  have hC : (integralPrimeExpDef sh 0 T δ (expDef_29 F) : ℂ) =
      (∑ σ : G, complexSumDef_76 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, complexSumDef_76 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← aux_sym_6595]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * aux_sym_7858 +
      aux_sym_755 / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, complexSumDef_76 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [sum_of_complex_lem_23, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [integral_complex_eq_lem_5, neg_mul]
    push_cast
    ring
  have h_step_21907 : Integrable fun t : ℝ =>
      (∑ σ : G, complexSumDef_76 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (h_step_52772 σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, complexSumDef_76 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, integralComplexDef_11 T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re h_step_21907
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, complex_norm_eq_lem_14,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, integralComplexDef_11 T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, integralComplexDef_11 T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have aux_sym_6647 : ∀ t : ℝ, (∑ σ : G, complexSumDef_76 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.aux_sym_71 T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← sum_eq_lem_437, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.aux_sym_71 T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (h_step_47151 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← sum_eq_lem_437, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have h_step_33033 : (∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.integralSumDef_2 T δ F := by
    simp_rw [aux_sym_6647]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold AuxNs208.integralSumDef_2
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [AuxNs208.aux_sym_257, Complex.mul_re, aux_eq_zero_lem_101, zero_mul, sub_zero]
    ring
  have aux_sym_8919 := congrArg Complex.re hC
  rw [hres] at aux_sym_8919
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at aux_sym_8919
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h_step_33033, hmid] at aux_sym_8919
  exact aux_sym_8919

end aux_sym_10207
