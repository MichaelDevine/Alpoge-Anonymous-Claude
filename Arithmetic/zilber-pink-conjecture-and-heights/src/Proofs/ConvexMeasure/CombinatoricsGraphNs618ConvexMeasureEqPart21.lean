module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsFrameIntegrablePrimeEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1870
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem convex_measure_eq_zero_lem_1002 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : convex_measure_eq_lem_5644 k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem measurable_le_lem_32 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (convex_measure_eq_lem_5644 k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_eq_lem_2158 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) : ConvexMeasureNs1140 p (convex_measure_eq_lem_5644 k f) := by
  refine ⟨measurable_le_lem_32 k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (convex_measure_eq_zero_lem_1002 k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem convex_measure_lt_lem_112 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) : ConvexMeasureNs1140 p (f - convex_measure_eq_lem_5644 k f) :=
  hf.core_arithmetic_prop_lem_12 (measurable_le_lem_32 k hf.1)

theorem convex_measure_eq_lem_6006 (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - convex_measure_eq_lem_5644 k f μ) * (2 * (convex_measure_eq_lem_5644 k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (convex_measure_eq_lem_5644 k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (convex_measure_eq_lem_5644 k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - convex_measure_eq_lem_5644 k f μ = μ / k := by
    unfold convex_measure_eq_lem_5644
    rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
    · left
      rw [max_eq_right h]
      push_cast
      ring
    · rw [max_eq_left h]
      by_cases hle : Real.toNNReal μ / k ≤ f μ
      · right
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hμ.le]
        ring
      · left
        have h0 : f μ - Real.toNNReal μ / k = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0] at h ⊢
        have core_arithmetic_eq_zero_lem_46 : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [core_arithmetic_eq_zero_lem_46]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem integral_eq_lem_358 (g : ℝ → ℝ) :
    ∫ μ, g μ ∂zmodDef_38 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : zmodDef_38 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem integral_eq_lem_398 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * convex_measure_eq_lem_5644 k f μ ∂zmodDef_38 p) -
        (k : ℝ) ^ 2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ^ 2 ∂zmodDef_38 p + ∫ μ, ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) ^ 2 ∂zmodDef_38 p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (convex_measure_eq_lem_5644 k f μ : ℝ) - f μ) := by
  have he := convex_measure_eq_lem_2158 k hf
  have hr := convex_measure_lt_lem_112 k hf
  have h0 := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.convex_measure_eq_zero_lem_476 (p := p)
  have core_arithmetic_le_lem_4728 : Integrable (fun μ => (f μ : ℝ) * convex_measure_eq_lem_5644 k f μ) (zmodDef_38 p) := ConvexMeasureFrameNs.integrable_abs_integral_eq_lem hf he h0
  have core_arithmetic_le_lem_2850 : Integrable (fun μ => (convex_measure_eq_lem_5644 k f μ : ℝ) ^ 2) (zmodDef_38 p) := by
    simpa [sq] using ConvexMeasureFrameNs.integrable_abs_integral_eq_lem he he h0
  have core_arithmetic_le_lem_3670 : Integrable (fun μ => ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) ^ 2) (zmodDef_38 p) := by
    simpa [sq] using ConvexMeasureFrameNs.integrable_abs_integral_eq_lem hr hr h0
  rw [← integral_add core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have mvpolyPolyDef_950 : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * convex_measure_eq_lem_5644 k f a))) (zmodDef_38 p) :=
    (core_arithmetic_le_lem_4728.const_mul _).const_mul _
  have core_arithmetic_eq_lem_9840 : Integrable (fun a => (k : ℝ) ^ 2 * ((convex_measure_eq_lem_5644 k f a : ℝ) ^ 2 + ((f - convex_measure_eq_lem_5644 k f) a : ℝ) ^ 2))
      (zmodDef_38 p) := (core_arithmetic_le_lem_2850.add core_arithmetic_le_lem_3670).const_mul _
  rw [← integral_sub mvpolyPolyDef_950 core_arithmetic_eq_lem_9840, integral_eq_lem_358, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) = f μ - convex_measure_eq_lem_5644 k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (convex_measure_eq_zero_lem_1002 k f μ)]
  simp only [hsub]
  have coreArithmeticDef_2274 := convex_measure_eq_lem_6006 k f hμ0
  field_simp
  linear_combination coreArithmeticDef_2274

end AnalyticZeroFree.ConvexMeasureNs1870
