module
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureNs466
public import Proofs.ConvexMeasure.ConvexMeasureNs370ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree

variable {e : ℝ → ℝ} {η h : ℝ}

namespace ConvexMeasureNs1158

theorem exp_le_lem_482 (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end ConvexMeasureNs1158

open ConvexMeasureNs1158

theorem core_arithmetic_eq_zero_of_abs_lem_6 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (coreArithmeticDef_400 η h : ℤ) < |r|) : expDef_44 e h r = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hs := he.supp _ coeff_ne_zero_of_val_lem
  have hρ : η / h ≤ (coreArithmeticDef_400 η h : ℝ) := Nat.le_ceil _
  have h1 : ((coreArithmeticDef_400 η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (coreArithmeticDef_400 η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, exp_le_lem_482       hη val_fld_128]

namespace ConvexMeasureNs1158

theorem sum_mem_lem_1324 (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, expDef_44 e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), expDef_44 e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem sum_le_lem_1440 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, expDef_44 e h r =
      ∑ r ∈ s.filter (fun r => -(coreArithmeticDef_400 η h : ℤ) ≤ r ∧ r ≤ coreArithmeticDef_400 η h), expDef_44 e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact core_arithmetic_eq_zero_of_abs_lem_6 he hη val_fld_128 hh (by rw [lt_abs]; omega)

theorem sum_le_lem_338 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    sumDef_582 e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(coreArithmeticDef_400 η h : ℤ) ≤ r ∧ r ≤ coreArithmeticDef_400 η h), expDef_44 e h r) / sumDef_574 e η h := by
  rw [sumDef_582, sum_mem_lem_1324, sum_le_lem_1440 he hη val_fld_128 hh]

theorem convex_measure_le_lem_2260 (he : ConvexMeasureNs466 η e) : 0 ≤ sumDef_574 e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end ConvexMeasureNs1158

theorem convex_measure_le_lem_3464 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ sumDef_574 e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have h_eq_hyp_32 : η / (9 * h) = η / h / 9 := by field_simp
  have h_step_hyp_39898 : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have h_le_hyp_3390 : η / h / 9 < (M : ℝ) + 1 := by rw [← h_eq_hyp_32, hM]; exact Nat.lt_floor_add_one _
  have h_norm_le_hyp_96 : M ≤ coreArithmeticDef_400 η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(coreArithmeticDef_400 η h : ℤ)) (coreArithmeticDef_400 η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ expDef_44 e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have h_mvpoly_poly_hyp_12 : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans h_step_hyp_39898
    rw [abs_le] at h_mvpoly_poly_hyp_12
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr h_mvpoly_poly_hyp_12.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, expDef_44 e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ polynomial_rings_le_of_mvpoly_poly_lem_152
    _ ≤ sumDef_574 e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem convex_measure_eq_lem_5298 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    sumDef_582 e η h j₁ j₂ t + sumDef_582 e η h j₂ j₃ t = sumDef_582 e η h j₁ j₃ t := by
  rw [sumDef_582, sumDef_582, sumDef_582, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem convex_measure_mem_lem_334 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : sumDef_582 e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < sumDef_574 e η h := lt_of_lt_of_le (by positivity) (convex_measure_le_lem_3464 he hη val_fld_128 hh hh')
  rw [sum_le_lem_338 he hη val_fld_128 hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, sumDef_574]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem convex_measure_eq_zero_lem_828 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - coreArithmeticDef_400 η h) (j₂ + coreArithmeticDef_400 η h)) : sumDef_582 e η h j₁ j₂ t = 0 := by
  rw [sum_le_lem_338 he hη val_fld_128 hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(coreArithmeticDef_400 η h : ℤ) ≤ r ∧ r ≤ coreArithmeticDef_400 η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem convex_measure_eq_lem_2484 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + coreArithmeticDef_400 η h) (j₂ - coreArithmeticDef_400 η h)) :
    sumDef_582 e η h j₁ j₂ t = 1 := by
  have hS : 0 < sumDef_574 e η h := lt_of_lt_of_le (by positivity) (convex_measure_le_lem_3464 he hη val_fld_128 hh hh')
  rw [sum_le_lem_338 he hη val_fld_128 hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(coreArithmeticDef_400 η h : ℤ) ≤ r ∧ r ≤ coreArithmeticDef_400 η h) =
      Finset.Icc (-(coreArithmeticDef_400 η h : ℤ)) (coreArithmeticDef_400 η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem mono_prop_lem (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (sumDef_582 e η h j₁ j₂) (Set.Iic (j₂ - coreArithmeticDef_400 η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [sum_le_lem_338 he hη val_fld_128 hh, sum_le_lem_338 he hη val_fld_128 hh]
  apply div_le_div_of_nonneg_right _ (convex_measure_le_lem_2260 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem convex_measure_prop_lem_1712 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (sumDef_582 e η h j₁ j₂) (Set.Ici (j₁ + coreArithmeticDef_400 η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [sum_le_lem_338 he hη val_fld_128 hh, sum_le_lem_338 he hη val_fld_128 hh]
  apply div_le_div_of_nonneg_right _ (convex_measure_le_lem_2260 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem exp_abs_le_lem_22 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - expDef_44 e h (t - j)| ≤ 5 * h / η :=
  ConvexMeasureNs370.exp_abs_le_lem_44 he hη val_fld_128 hh hh' hβ hμ

theorem exp_sum_integral_le_lem_8 (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / sumDef_574 e η h ≤
      (∫ μ, IsLogLtPred2 e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + coreArithmeticDef_400 η h) * h)) * h / η ^ 2 :=
  ConvexMeasureNs370.exp_sum_integral_le_lem_4 he hη val_fld_128 hh hh' hβ j₁ j₂

theorem exp_sum_le_lem (he : ConvexMeasureNs466 η e) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / sumDef_574 e η h ≤
      100 * (β * Real.exp ((j₂ + coreArithmeticDef_400 η h) * h)) / η :=
  ConvexMeasureNs370.exp_sum_le_lem_4 he hη val_fld_128 hh hh' hβ j₁ j₂

end AnalyticZeroFree
