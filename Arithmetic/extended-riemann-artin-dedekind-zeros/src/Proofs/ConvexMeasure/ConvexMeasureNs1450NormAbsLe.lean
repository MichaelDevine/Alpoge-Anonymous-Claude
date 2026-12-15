module

public import Proofs.ConvexMeasure.ConvexMeasureNs1450Integral12
public import Proofs.ConvexMeasure.ConvexMeasureNs1658AbsIntegralLe

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs1450

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_abs_le_of_measurable_lem {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖integralDef_12 T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set PolynomialRingsNs1434 := |F 0| + V with h_step_hyp_33758
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with h_step_hyp_46612
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have val_fld_1900 : 0 ≤ PolynomialRingsNs1434 := by positivity
  have hE : 0 < E := Real.exp_pos _
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x ∈ Set.Icc 0 T, |F x| ≤ PolynomialRingsNs1434 := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have matrix_linear_eq_lem_5150 : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 u hu
    refine Real.exp_le_exp.2 ?_
    have h_le_hyp_12114 : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul h_le_hyp_12114 hu.2 hu.1 (by positivity)
    linarith
  set K1 := PolynomialRingsNs1434 * E + E * V + E * (PolynomialRingsNs1434 * E) with h_step_hyp_32050
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := PolynomialRingsNs1434 * E * T with h_step_hyp_61110
  have val_fld_5594 : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with matrix_linear_exists_lem_1318
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 => ?_⟩
  set linear_recurrence_eq_lem_96 : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with core_arithmetic_eq_zero_lem_46
  have hL : integralDef_12 T F (a + t * I) = ∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have polynomial_rings_eq_lem_496 : ∀ u ∈ Set.Icc 0 T, ‖linear_recurrence_eq_lem_96 u‖ ≤ PolynomialRingsNs1434 * E := fun u hu => by
    rw [core_arithmetic_eq_zero_lem_46, hnorm]
    exact mul_le_mul (supp_coeff_le_of_mvpoly_poly_lem_80 u hu) (matrix_linear_eq_lem_5150 a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 u hu) (Real.exp_pos _).le val_fld_1900
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ ≤ PolynomialRingsNs1434 * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact polynomial_rings_eq_lem_496 u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) val_fld_5594
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have core_arithmetic_eq_lem_1284 : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have h_lt_hyp_462 : 0 < |t| := by linarith
    obtain ⟨h, h_step_hyp_46598⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [h_step_hyp_46598]; exact div_pos Real.pi_pos h_lt_hyp_462
    have h_mem_hyp_2814 : h ≤ T := by
      rw [h_step_hyp_46598, div_le_iff₀ h_lt_hyp_462]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have h_step_hyp_7972 : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have h_deriv_hyp_28 : 0 < t := by rwa [abs_of_nonneg h0] at h_lt_hyp_462
        rw [h_step_hyp_46598, abs_of_pos h_deriv_hyp_28, mul_div_assoc', div_eq_iff h_deriv_hyp_28.ne']
        ring
      · right
        rw [h_step_hyp_46598, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases h_step_hyp_7972 with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with h_step_hyp_53444
    have h_step_hyp_41694 : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [h_step_hyp_53444, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [core_arithmetic_eq_zero_lem_46]
      linear_combination (F (v - h) : ℂ) * e
    have h_measurable_hyp_20 : AEStronglyMeasurable linear_recurrence_eq_lem_96 volume := by
      rw [core_arithmetic_eq_zero_lem_46]
      fun_prop
    have matrixLinearDef_1086 : IntervalIntegrable linear_recurrence_eq_lem_96 volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := PolynomialRingsNs1434 * E) measure_Icc_lt_top.ne h_measurable_hyp_20
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall polynomial_rings_eq_lem_496))
    have IsCoreArithmeticLePred400 : IntervalIntegrable (fun v => linear_recurrence_eq_lem_96 (v - h)) volume h (T + h) := by
      have := matrixLinearDef_1086.comp_sub_right h
      rwa [zero_add] at this
    have h_integrable_hyp_164 : IntervalIntegrable linear_recurrence_eq_lem_96 volume 0 h := matrixLinearDef_1086.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl h_mem_hyp_2814)
    have h_integrable_hyp_162 : IntervalIntegrable linear_recurrence_eq_lem_96 volume h T := matrixLinearDef_1086.mono_set (by
      rw [Set.uIcc_of_le h_mem_hyp_2814, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have IsMatrixLinearIffPred18 : IntervalIntegrable (fun v => linear_recurrence_eq_lem_96 (v - h)) volume h T := IsCoreArithmeticLePred400.mono_set (by
      rw [Set.uIcc_of_le h_mem_hyp_2814, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have IsAbsMemPred14 : IntervalIntegrable (fun v => linear_recurrence_eq_lem_96 (v - h)) volume T (T + h) := IsCoreArithmeticLePred400.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc h_mem_hyp_2814 le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals h_integrable_hyp_164 h_integrable_hyp_162
    have e2 := intervalIntegral.integral_add_adjacent_intervals IsMatrixLinearIffPred18 IsAbsMemPred14
    have hshift : ∫ v in h..(T + h), linear_recurrence_eq_lem_96 (v - h) = ∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have matrix_linear_eq_lem_9940 : ∫ v in h..T, (linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h)) =
        (∫ v in h..T, linear_recurrence_eq_lem_96 v) + c * ∫ v in h..T, linear_recurrence_eq_lem_96 (v - h) := by
      rw [intervalIntegral.integral_add h_integrable_hyp_162 (IsMatrixLinearIffPred18.const_mul c), intervalIntegral.integral_const_mul]
    have coreArithmeticDef_2274 : (1 + c) * ∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u = (∫ u in (0 : ℝ)..h, linear_recurrence_eq_lem_96 u) +
        (∫ v in h..T, (linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h))) + c * ∫ v in T..(T + h), linear_recurrence_eq_lem_96 (v - h) := by
      linear_combination (-1 : ℂ) * e1 - matrix_linear_eq_lem_9940 - c * e2 - c * hshift
    have IsConvexMeasureLtPred50 : ‖∫ u in (0 : ℝ)..h, linear_recurrence_eq_lem_96 u‖ ≤ PolynomialRingsNs1434 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := PolynomialRingsNs1434 * E)
        (f := linear_recurrence_eq_lem_96) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact polynomial_rings_eq_lem_496 u ⟨hu.1.le, hu.2.trans h_mem_hyp_2814⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have artinGaloisDef_1354 : ‖∫ v in T..(T + h), linear_recurrence_eq_lem_96 (v - h)‖ ≤ PolynomialRingsNs1434 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := PolynomialRingsNs1434 * E)
        (f := fun v => linear_recurrence_eq_lem_96 (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact polynomial_rings_eq_lem_496 (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have PolynomialRingsNs1006 : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h_mem_hyp_2814]
      refine Measure.integrableOn_of_bounded (M := 2 * PolynomialRingsNs1434 * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v core_arithmetic_eq_lem_15176
      have mvpoly_poly_eq_lem_1986 := abs_le.1 (supp_coeff_le_of_mvpoly_poly_lem_80 v ⟨by linarith [core_arithmetic_eq_lem_15176.1], core_arithmetic_eq_lem_15176.2⟩)
      have polynomial_rings_eq_lem_4406 := abs_le.1 (supp_coeff_le_of_mvpoly_poly_lem_80 (v - h) ⟨by linarith [core_arithmetic_eq_lem_15176.1], by linarith [core_arithmetic_eq_lem_15176.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * PolynomialRingsNs1434 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h))‖ ≤ ∫ v in h..T, ‖linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm h_mem_hyp_2814
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on h_mem_hyp_2814 (h_integrable_hyp_162.add (IsMatrixLinearIffPred18.const_mul c)).norm PolynomialRingsNs1006 ?_
            intro v core_arithmetic_eq_lem_15176
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_5150 a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 v ⟨by linarith [core_arithmetic_eq_lem_15176.1], core_arithmetic_eq_lem_15176.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact ArtinDedekindLSeries.ConvexMeasureNs1658.abs_integral_le_of_measurable_lem_2 hh h_mem_hyp_2814 hm hbv
        _ = E * (h * V) := by ring
    have core_arithmetic_mem_lem_832 : ‖c‖ ≤ E := by
      rw [h_step_hyp_41694, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact matrix_linear_eq_lem_5150 a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 h ⟨hh.le, h_mem_hyp_2814⟩
    have h_step_hyp_59336 : 1 ≤ ‖1 + c‖ := by
      rw [h_step_hyp_41694, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have h_eq_hyp_1326 : ‖∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ ≤ h * K1 := by
      have hS := mul_le_mul core_arithmetic_mem_lem_832 artinGaloisDef_1354 (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) h_step_hyp_59336
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, linear_recurrence_eq_lem_96 u‖ + ‖∫ v in h..T, (linear_recurrence_eq_lem_96 v + c * linear_recurrence_eq_lem_96 (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), linear_recurrence_eq_lem_96 (v - h)‖ := by
            rw [coreArithmeticDef_2274, ← norm_mul]
            exact norm_add₃_le
        _ ≤ PolynomialRingsNs1434 * E * h + E * (h * V) + E * (PolynomialRingsNs1434 * E * h) := by gcongr
        _ = h * K1 := by rw [h_step_hyp_32050]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, linear_recurrence_eq_lem_96 u‖ ≤ h * K1 := h_eq_hyp_1326
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [h_step_hyp_46598, div_mul_eq_mul_div, div_le_div_iff₀ h_lt_hyp_462 hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end ArtinDedekindLSeries.ConvexMeasureNs1450
