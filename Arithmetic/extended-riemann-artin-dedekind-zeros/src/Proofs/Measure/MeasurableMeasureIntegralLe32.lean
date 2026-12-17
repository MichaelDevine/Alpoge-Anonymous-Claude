module

public import Proofs.Measure.MeasureIntegralComplex17
public import Proofs.Measure.MeasurableMeasureIntegralLe30

@[expose] public section

namespace aux_sym_10207.AuxNs4591

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_le_of_measurable_lem {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖integralComplexDef_5 T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set aux_sym_6570 := |F 0| + V with h_step_29736
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with h_step_41183
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have aux_sym_3307 : 0 ≤ aux_sym_6570 := by positivity
  have hE : 0 < E := Real.exp_pos _
  have aux_sym_7917 : ∀ x ∈ Set.Icc 0 T, |F x| ≤ aux_sym_6570 := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have aux_sym_4200 : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a aux_sym_4153 aux_sym_2090 u hu
    refine Real.exp_le_exp.2 ?_
    have h_step_43564 : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul h_step_43564 hu.2 hu.1 (by positivity)
    linarith
  set K1 := aux_sym_6570 * E + E * V + E * (aux_sym_6570 * E) with h_step_28267
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := aux_sym_6570 * E * T with h_step_54070
  have aux_sym_9176 : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with aux_sym_9449
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t aux_sym_4153 aux_sym_2090 => ?_⟩
  set aux_sym_1305 : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with aux_sym_706
  have hL : integralComplexDef_5 T F (a + t * I) = ∫ u in (0 : ℝ)..T, aux_sym_1305 u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have aux_sym_989 : ∀ u ∈ Set.Icc 0 T, ‖aux_sym_1305 u‖ ≤ aux_sym_6570 * E := fun u hu => by
    rw [aux_sym_706, hnorm]
    exact mul_le_mul (aux_sym_7917 u hu) (aux_sym_4200 a aux_sym_4153 aux_sym_2090 u hu) (Real.exp_pos _).le aux_sym_3307
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ ≤ aux_sym_6570 * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact aux_sym_989 u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_9176
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have aux_sym_799 : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have h_step_12154 : 0 < |t| := by linarith
    obtain ⟨h, h_step_41166⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [h_step_41166]; exact div_pos Real.pi_pos h_step_12154
    have h_step_36435 : h ≤ T := by
      rw [h_step_41166, div_le_iff₀ h_step_12154]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have h_step_7003 : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have h_step_51736 : 0 < t := by rwa [abs_of_nonneg h0] at h_step_12154
        rw [h_step_41166, abs_of_pos h_step_51736, mul_div_assoc', div_eq_iff h_step_51736.ne']
        ring
      · right
        rw [h_step_41166, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases h_step_7003 with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with h_step_47321
    have h_step_36781 : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, aux_sym_1305 v + c * aux_sym_1305 (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [h_step_47321, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [aux_sym_706]
      linear_combination (F (v - h) : ℂ) * e
    have h_step_7699 : AEStronglyMeasurable aux_sym_1305 volume := by
      rw [aux_sym_706]
      fun_prop
    have aux_sym_7350 : IntervalIntegrable aux_sym_1305 volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := aux_sym_6570 * E) measure_Icc_lt_top.ne h_step_7699
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall aux_sym_989))
    have aux_sym_8671 : IntervalIntegrable (fun v => aux_sym_1305 (v - h)) volume h (T + h) := by
      have := aux_sym_7350.comp_sub_right h
      rwa [zero_add] at this
    have h_step_51647 : IntervalIntegrable aux_sym_1305 volume 0 h := aux_sym_7350.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl h_step_36435)
    have h_step_49263 : IntervalIntegrable aux_sym_1305 volume h T := aux_sym_7350.mono_set (by
      rw [Set.uIcc_of_le h_step_36435, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have aux_sym_1469 : IntervalIntegrable (fun v => aux_sym_1305 (v - h)) volume h T := aux_sym_8671.mono_set (by
      rw [Set.uIcc_of_le h_step_36435, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have aux_sym_4450 : IntervalIntegrable (fun v => aux_sym_1305 (v - h)) volume T (T + h) := aux_sym_8671.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc h_step_36435 le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals h_step_51647 h_step_49263
    have e2 := intervalIntegral.integral_add_adjacent_intervals aux_sym_1469 aux_sym_4450
    have hshift : ∫ v in h..(T + h), aux_sym_1305 (v - h) = ∫ u in (0 : ℝ)..T, aux_sym_1305 u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have aux_sym_7858 : ∫ v in h..T, (aux_sym_1305 v + c * aux_sym_1305 (v - h)) =
        (∫ v in h..T, aux_sym_1305 v) + c * ∫ v in h..T, aux_sym_1305 (v - h) := by
      rw [intervalIntegral.integral_add h_step_49263 (aux_sym_1469.const_mul c), intervalIntegral.integral_const_mul]
    have aux_sym_8526 : (1 + c) * ∫ u in (0 : ℝ)..T, aux_sym_1305 u = (∫ u in (0 : ℝ)..h, aux_sym_1305 u) +
        (∫ v in h..T, (aux_sym_1305 v + c * aux_sym_1305 (v - h))) + c * ∫ v in T..(T + h), aux_sym_1305 (v - h) := by
      linear_combination (-1 : ℂ) * e1 - aux_sym_7858 - c * e2 - c * hshift
    have aux_sym_9583 : ‖∫ u in (0 : ℝ)..h, aux_sym_1305 u‖ ≤ aux_sym_6570 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := aux_sym_6570 * E)
        (f := aux_sym_1305) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact aux_sym_989 u ⟨hu.1.le, hu.2.trans h_step_36435⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have aux_sym_9270 : ‖∫ v in T..(T + h), aux_sym_1305 (v - h)‖ ≤ aux_sym_6570 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := aux_sym_6570 * E)
        (f := fun v => aux_sym_1305 (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact aux_sym_989 (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have aux_sym_4592 : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h_step_36435]
      refine Measure.integrableOn_of_bounded (M := 2 * aux_sym_6570 * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v aux_sym_6589
      have aux_sym_8407 := abs_le.1 (aux_sym_7917 v ⟨by linarith [aux_sym_6589.1], aux_sym_6589.2⟩)
      have aux_sym_6691 := abs_le.1 (aux_sym_7917 (v - h) ⟨by linarith [aux_sym_6589.1], by linarith [aux_sym_6589.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * aux_sym_6570 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (aux_sym_1305 v + c * aux_sym_1305 (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (aux_sym_1305 v + c * aux_sym_1305 (v - h))‖ ≤ ∫ v in h..T, ‖aux_sym_1305 v + c * aux_sym_1305 (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm h_step_36435
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on h_step_36435 (h_step_49263.add (aux_sym_1469.const_mul c)).norm aux_sym_4592 ?_
            intro v aux_sym_6589
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (aux_sym_4200 a aux_sym_4153 aux_sym_2090 v ⟨by linarith [aux_sym_6589.1], aux_sym_6589.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact aux_sym_10207.MeasurableMeasureNs97.integral_le_of_measurable_lem_3 hh h_step_36435 hm hbv
        _ = E * (h * V) := by ring
    have aux_sym_7077 : ‖c‖ ≤ E := by
      rw [h_step_36781, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact aux_sym_4200 a aux_sym_4153 aux_sym_2090 h ⟨hh.le, h_step_36435⟩
    have h_step_52498 : 1 ≤ ‖1 + c‖ := by
      rw [h_step_36781, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have h_step_7688 : ‖∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ ≤ h * K1 := by
      have hS := mul_le_mul aux_sym_7077 aux_sym_9270 (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) h_step_52498
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, aux_sym_1305 u‖ + ‖∫ v in h..T, (aux_sym_1305 v + c * aux_sym_1305 (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), aux_sym_1305 (v - h)‖ := by
            rw [aux_sym_8526, ← norm_mul]
            exact norm_add₃_le
        _ ≤ aux_sym_6570 * E * h + E * (h * V) + E * (aux_sym_6570 * E * h) := by gcongr
        _ = h * K1 := by rw [h_step_28267]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, aux_sym_1305 u‖ ≤ h * K1 := h_step_7688
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [h_step_41166, div_mul_eq_mul_div, div_le_div_iff₀ h_step_12154 hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end aux_sym_10207.AuxNs4591
