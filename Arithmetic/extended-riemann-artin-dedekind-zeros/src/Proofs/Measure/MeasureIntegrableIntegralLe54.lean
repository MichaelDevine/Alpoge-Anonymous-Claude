module

public import Proofs.Measure.MeasureIntegrableIntegralLe79
public import Proofs.Measure.MeasurableMeasureIntegralLe29

@[expose] public section

namespace aux_sym_10207.AuxNs4591

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace MeasureIntegrableNs51

theorem aux_le_lem_8328 {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) : ∃ M : ℝ, ∀ u ∈ Set.Icc 0 T, |F u| ≤ M := by
  refine ⟨|F 0| + (eVariationOn F (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := eVariationOn.edist_le F hu h0
  have h2 : dist (F u) (F 0) ≤ (eVariationOn F (Set.Icc 0 T)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hbv h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (F u) (F 0)
  linarith

theorem continuous_lem_79 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (τ : G) :
    Continuous (integralComplexDef_5 T (F τ)) := by
  obtain ⟨M, hM⟩ := aux_le_lem_8328 hT.le (hF τ).2.1
  exact (complex_deriv_of_measurable_lem hT.le (hF τ).1 hM).continuous

theorem continuous_lem_112 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (σ : G) :
    Continuous (complexSumDef_76 T F σ) := by
  unfold complexSumDef_76
  exact continuous_finsetSum _ fun τ _ =>
    (continuous_lem_79 hT hF _).mul ((continuous_lem_79 hT hF _).comp continuous_neg)

theorem integrable_lem_70 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (σ : G) (c : ℝ) :
    Integrable (fun t : ℝ => complexSumDef_76 T F σ (c + t * I)) := by
  choose AuxStruct245 h_step_41877 using fun τ => norm_le_of_measurable_lem hT (hF τ).1 (hF τ).2.1 (-|c|) |c|
  set S : ℝ := ∑ τ : G, AuxStruct245 (σ * τ) * AuxStruct245 τ with hS
  have hP : ∀ t : ℝ, ‖complexSumDef_76 T F σ (c + t * I)‖ ≤ S / (1 + |t|) ^ 2 := by
    intro t
    unfold complexSumDef_76
    rw [hS, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    have h1 := h_step_41877 (σ * τ) c t (neg_abs_le c) (le_abs_self c)
    have h2 := h_step_41877 τ (-c) (-t) (neg_le_neg (le_abs_self c)) (neg_le_abs c)
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [← hneg, abs_neg] at h2
    calc ‖integralComplexDef_5 T (F (σ * τ)) (c + t * I)‖ * ‖integralComplexDef_5 T (F τ) (-(c + t * I))‖
        ≤ AuxStruct245 (σ * τ) / (1 + |t|) * (AuxStruct245 τ / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = AuxStruct245 (σ * τ) * AuxStruct245 τ / (1 + |t|) ^ 2 := by field_simp
  have hg : Integrable (fun t : ℝ => |S| * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul _
  refine hg.mono' ((continuous_lem_112 hT hF σ).comp
    (by fun_prop : Continuous fun t : ℝ => (c : ℂ) + t * I)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have hx : 0 < 1 + |t| := by positivity
  calc ‖complexSumDef_76 T F σ (c + t * I)‖ ≤ S / (1 + |t|) ^ 2 := hP t
    _ ≤ |S| / (1 + |t|) ^ 2 := div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
    _ ≤ |S| * (1 + t ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg S)
        apply inv_anti₀ (by positivity)
        nlinarith [abs_nonneg t, sq_abs t]

theorem integrable_integral_lem_4 {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (σ : G) (c a : ℝ)
    {S : Set ℝ} (aux_sym_4200 : IntegrableOn (fun y : ℝ => cexp (-(a : ℂ) * y)) S) :
    Integrable (fun t : ℝ =>
      complexSumDef_76 T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y))) ∧
    IntegrableOn (fun y : ℝ => (aux_decl_489 T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) S ∧
    ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y)) =
      2 * Real.pi * ∫ y in S, (aux_decl_489 T F σ y : ℂ) * cexp (((c : ℂ) - a) * y) := by
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hPi := integrable_lem_70 hT hF σ c
  have hcont : Continuous (fun z : ℝ × ℝ =>
      complexSumDef_76 T F σ (c + z.1 * I) * cexp (-((a + z.1 * I) * z.2))) :=
    ((continuous_lem_112 hT hF σ).comp (by fun_prop)).mul (by fun_prop)
  have hint : Integrable (fun z : ℝ × ℝ =>
      complexSumDef_76 T F σ (c + z.1 * I) * cexp (-((a + z.1 * I) * z.2)))
      (volume.prod (volume.restrict S)) := by
    have hg := (Integrable.norm hPi).mul_prod (Integrable.norm aux_sym_4200)
    refine hg.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖complexSumDef_76 T F σ (c + z.1 * I) * cexp (-((a + z.1 * I) * z.2))‖ ≤
      ‖complexSumDef_76 T F σ (c + z.1 * I)‖ * ‖cexp (-(a : ℂ) * z.2)‖
    rw [norm_mul]
    apply le_of_eq
    congr 1
    rw [Complex.norm_exp, Complex.norm_exp]
    congr 1
    simp
  have aux_sym_7472 : ∀ y : ℝ, ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y)) =
      2 * Real.pi * ((aux_decl_489 T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) := by
    intro y
    have hsplit : ∀ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y)) =
        cexp (((c : ℂ) - a) * y) * (complexSumDef_76 T F σ (c + t * I) * cexp (-((c + t * I) * y))) := by
      intro t
      rw [show (-(((a : ℂ) + t * I) * y) : ℂ) = ((c : ℂ) - a) * y + -(((c : ℂ) + t * I) * y) by ring,
        Complex.exp_add]
      ring
    have hX : ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((c + t * I) * y)) =
        2 * Real.pi * (aux_decl_489 T F σ y : ℂ) := by
      rw [← integral_lem_7 hT hF σ c y, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    calc ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y))
        = ∫ t : ℝ, cexp (((c : ℂ) - a) * y) *
            (complexSumDef_76 T F σ (c + t * I) * cexp (-((c + t * I) * y))) :=
          integral_congr_ae (ae_of_all _ hsplit)
      _ = cexp (((c : ℂ) - a) * y) *
            ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((c + t * I) * y)) :=
          integral_const_mul _ _
      _ = 2 * Real.pi * ((aux_decl_489 T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) := by rw [hX]; ring
  have hL : ∀ t : ℝ, complexSumDef_76 T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y)) =
      ∫ y in S, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y)) :=
    fun t => (integral_const_mul _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · exact hint.integral_prod_left.congr (ae_of_all _ fun t => (hL t).symm)
  · refine (hint.integral_prod_right.const_mul (1 / (2 * (Real.pi : ℂ)))).congr
      (ae_of_all _ fun y => ?_)
    show 1 / (2 * (Real.pi : ℂ)) *
        ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y)) = _
    rw [aux_sym_7472 y, ← mul_assoc, one_div_mul_cancel hπ, one_mul]
  · calc ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * ∫ y in S, cexp (-((a + t * I) * y))
        = ∫ t : ℝ, ∫ y in S, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y)) :=
          integral_congr_ae (ae_of_all _ hL)
      _ = ∫ y in S, ∫ t : ℝ, complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y)) :=
          integral_integral_swap (f := fun (t : ℝ) (y : ℝ) =>
            complexSumDef_76 T F σ (c + t * I) * cexp (-((a + t * I) * y))) hint
      _ = ∫ y in S, 2 * Real.pi * ((aux_decl_489 T F σ y : ℂ) * cexp (((c : ℂ) - a) * y)) :=
          integral_congr_ae (ae_of_all _ aux_sym_7472)
      _ = _ := integral_const_mul _ _

end MeasureIntegrableNs51

open MeasureIntegrableNs51 in
theorem integrable_integral_lem {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (σ : G)
    {b c0 c1 : ℝ} (h0 : c0 < 1) (h1 : 1 < c1) :
    Integrable (fun t : ℝ => complexSumDef_76 T F σ (c1 - b + t * I) / (c1 - 1 + t * I)) ∧
    Integrable (fun t : ℝ => complexSumDef_76 T F σ (c0 - b + t * I) / (c0 - 1 + t * I)) ∧
    1 / (2 * Real.pi) * (∫ t : ℝ, complexSumDef_76 T F σ (c1 - b + t * I) / (c1 - 1 + t * I)) -
      1 / (2 * Real.pi) * (∫ t : ℝ, complexSumDef_76 T F σ (c0 - b + t * I) / (c0 - 1 + t * I)) =
      complexSumDef_76 T F σ (1 - b) := by
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hR : ∀ t : ℝ, ∫ y in Set.Ioi (0:ℝ), cexp (-((((c1 - 1 : ℝ) : ℂ) + t * I) * y)) =
      1 / (((c1 - 1 : ℝ) : ℂ) + t * I) := by
    intro t
    have h_step_2675 : (-(((c1 - 1 : ℝ) : ℂ) + t * I)).re = -(c1 - 1) := by simp
    have aux_sym_8919 : (-(((c1 - 1 : ℝ) : ℂ) + t * I)).re < 0 := by rw [h_step_2675]; linarith
    simp_rw [← neg_mul]
    rw [integral_exp_mul_complex_Ioi aux_sym_8919 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_div_neg_eq]
  have hL : ∀ t : ℝ, ∫ y in Set.Iic (0:ℝ), cexp (-((((c0 - 1 : ℝ) : ℂ) + t * I) * y)) =
      -(1 / (((c0 - 1 : ℝ) : ℂ) + t * I)) := by
    intro t
    have h_step_2675 : (-(((c0 - 1 : ℝ) : ℂ) + t * I)).re = -(c0 - 1) := by simp
    have aux_sym_8919 : 0 < (-(((c0 - 1 : ℝ) : ℂ) + t * I)).re := by rw [h_step_2675]; linarith
    simp_rw [← neg_mul]
    rw [integral_exp_mul_complex_Iic aux_sym_8919 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_div_neg_eq_neg_one_div]
  have h_step_38270 : IntegrableOn (fun y : ℝ => cexp (-((c1 - 1 : ℝ) : ℂ) * y)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
  have h_step_13604 : IntegrableOn (fun y : ℝ => cexp (-((c0 - 1 : ℝ) : ℂ) * y)) (Set.Iic 0) :=
    integrableOn_exp_mul_complex_Iic (by simp; linarith) 0
  obtain ⟨iR, aux_sym_10144, aux_sym_3783⟩ := integrable_integral_lem_4 hT hF σ (c1 - b) (c1 - 1) h_step_38270
  obtain ⟨iL, aux_sym_3518, eL⟩ := integrable_integral_lem_4 hT hF σ (c0 - b) (c0 - 1) h_step_13604
  have aux_sym_10234 : ((c1 - b : ℝ) : ℂ) - ((c1 - 1 : ℝ) : ℂ) = 1 - b := by push_cast; ring
  have h_step_18726 : ((c0 - b : ℝ) : ℂ) - ((c0 - 1 : ℝ) : ℂ) = 1 - b := by push_cast; ring
  rw [aux_sym_10234] at aux_sym_10144 aux_sym_3783
  rw [h_step_18726] at aux_sym_3518 eL
  have aux_sym_10732 : (fun t : ℝ => complexSumDef_76 T F σ (c1 - b + t * I) / (c1 - 1 + t * I)) =
      fun t : ℝ => complexSumDef_76 T F σ (((c1 - b : ℝ) : ℂ) + t * I) *
        ∫ y in Set.Ioi (0:ℝ), cexp (-((((c1 - 1 : ℝ) : ℂ) + t * I) * y)) := by
    funext t
    rw [hR t]
    push_cast
    ring
  have fL : (fun t : ℝ => complexSumDef_76 T F σ (c0 - b + t * I) / (c0 - 1 + t * I)) =
      fun t : ℝ => -(complexSumDef_76 T F σ (((c0 - b : ℝ) : ℂ) + t * I) *
        ∫ y in Set.Iic (0:ℝ), cexp (-((((c0 - 1 : ℝ) : ℂ) + t * I) * y))) := by
    funext t
    rw [hL t]
    push_cast
    ring
  have h2 : ∀ X : ℂ, 1 / (2 * (Real.pi : ℂ)) * (2 * Real.pi * X) = X := fun X => by
    rw [← mul_assoc, one_div_mul_cancel hπ, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_10732]
    exact iR
  · rw [fL]
    exact iL.neg
  · rw [aux_sym_10732, fL, integral_neg, aux_sym_3783, eL, ← integral_complex_eq_lem_10 hT hF σ (1 - b),
      ← intervalIntegral.integral_Iic_add_Ioi aux_sym_3518 aux_sym_10144, mul_neg, h2, h2]
    ring

end aux_sym_10207.AuxNs4591
