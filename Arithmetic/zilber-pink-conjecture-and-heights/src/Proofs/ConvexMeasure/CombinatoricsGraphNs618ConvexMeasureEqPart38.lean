module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree

open AnalyticZeroFree.WittSubspaceNs8

section
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}

theorem convex_measure_eq_zero_lem_950 (A α : ℕ) (x : ℝ) : 0 ≤ absDef_2 A α x ∧ absDef_2 A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem convex_measure_eq_zero_lem_580 (A α : ℕ) : absDef_2 A α 0 = 0 := by
  unfold absDef_2
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem exp_integral_le_lem_16 (g : CoreArithmeticNs2422) (L : ℕ) : 0 < g.convexMeasureDef_266 L := by
  unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
  exact mul_pos g.val_fld_5168 (Real.exp_pos _)

theorem exp_integral_le_lem_26 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α a : Fin (2 ^ h)) :
    IsIntegralLePred4 hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.convexMeasureDef_266 L),
      (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := exp_integral_le_lem_16 g L
  set Q : ℝ → ℝ := fun μ => (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a 0 μ : ℝ) -
      ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by
    have core_arithmetic_eq_lem_23628 := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) core_arithmetic_eq_lem_23628
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.prop_fld_920
  have h_deriv_hyp_20 : 0 < wd := hT.sqrt_lt_lem_10
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.convexMeasureDef_266 L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.convexMeasureDef_266 L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases h_log_height_le_hyp_6 : g.convexMeasureDef_266 L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h_log_height_le_hyp_6)]
      · rw [Set.indicator_of_notMem (fun h' => h_log_height_le_hyp_6 (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [core_arithmetic_eq_lem_11090 hR hT hE α a 0 hμ (not_lt.1 h_log_height_le_hyp_6)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have h_step_hyp_62506 : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, convex_measure_eq_zero_lem_592 matrix_linear_eq_zero_lem_508 hℓ h_deriv_hyp_20 h1, convex_measure_eq_zero_lem_580, if_neg h2]
    simp
  have h_measurable_hyp_10 : Measurable Q := by
    have hφ := measurable_le_lem_6 g L m ℓ wd
    have h_not_hyp_146 : Measurable fun μ => absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd μ) := by
      unfold absDef_2
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((h_not_hyp_146.sub hind).pow_const 2).div measurable_id
  have h_val_hyp_54 : IntegrableOn Q (Set.Ioi (g.convexMeasureDef_266 L)) := by
    have h_step_hyp_24194 : g.convexMeasureDef_266 L ≤ R := by
      have e1 : g.convexMeasureDef_266 L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.prop_fld_1486
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.convexMeasureDef_266 L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi h_step_hyp_24194]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.convexMeasureDef_266 L)⁻¹) ?_ h_measurable_hyp_10.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := convex_measure_eq_zero_lem_950 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd μ)
        have hsq : (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have h_nat_deg_hyp_20 : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg h_nat_deg_hyp_20]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.convexMeasureDef_266 L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (h_step_hyp_62506 μ hμ).symm) measurableSet_Ioi
  rw [show IsIntegralLePred4 hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, polynomial_rings_le_of_mvpoly_poly_lem_152]
  refine integral_mono_of_nonneg ?_ h_val_hyp_54 ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (exp_le_lem_174 hR hT hE α a hμ) hμ0.le

theorem log_le_lem_1266 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.ideal_prime_card_le_lem_2
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.core_arithmetic_le_lem_2526
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.prop_fld_1322
  have h_lt_hyp_1032 : 0 < g.η := g.val_fld_6058
  have hX : Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) ≤ (m : ℝ) / 24 := hR.log_le_lem_520
  have complex_analytic_lt_lem_12 : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have deriv_coeff_nat_deg_le_lem_6 : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right complex_analytic_lt_lem_12 (by positivity)
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) = X at *
  have h_ne_zero_hyp_1938 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h_step_hyp_17392 : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη h_lt_hyp_1032.le (by positivity)) deriv_coeff_nat_deg_le_lem_6
  have h_le_hyp_8074 : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have core_arithmetic_prop_lem_2620 : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_ne_zero_hyp_1938.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ h_ne_zero_hyp_1938.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem sum_integral_le_lem_6 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a d μ : ℝ) -
            ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), IsIntegralLePred4 hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have core_arithmetic_eq_lem_23628 := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) core_arithmetic_eq_lem_23628
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), IsIntegralLePred4 hT ℓ α a d =
      IsIntegralLePred4 hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), IsIntegralLePred4 hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), IsIntegralLePred4 hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have h_step_hyp_6826 := hE.2.2.2.1
    push_cast at h_step_hyp_6826
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), IsIntegralLePred4 hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.convexMeasureDef_266 L),
            (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => exp_integral_le_lem_26 hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.convexMeasureDef_266 L),
            (absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.convexMeasureDef_266 L),
            (absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left h_step_hyp_6826 (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), IsIntegralLePred4 hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => log_sum_le_lem_18 hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (log_le_lem_1266 hR)

end

end AnalyticZeroFree
