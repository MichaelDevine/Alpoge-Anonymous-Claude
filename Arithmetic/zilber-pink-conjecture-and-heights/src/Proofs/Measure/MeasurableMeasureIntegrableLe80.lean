module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasureIntegrableIntegralMem5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833.AuxNs5807
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_sym_9584 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : nnreal_aux_2 k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem measurable_of_nnreal_lem_10 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (nnreal_aux_2 k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem of_nnreal_lem_131 (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) : aux_sym_5666 p (nnreal_aux_2 k f) := by
  refine ⟨measurable_of_nnreal_lem_10 k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (aux_sym_9584 k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem of_nnreal_lem_144 (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) : aux_sym_5666 p (f - nnreal_aux_2 k f) :=
  hf.aux_sym_60 (measurable_of_nnreal_lem_10 k hf.1)

theorem of_nnreal_lem_388 (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - nnreal_aux_2 k f μ) * (2 * (nnreal_aux_2 k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (nnreal_aux_2 k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (nnreal_aux_2 k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - nnreal_aux_2 k f μ = μ / k := by
    unfold nnreal_aux_2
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
        have aux_sym_706 : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [aux_sym_706]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem integral_eq_lem_92 (g : ℝ → ℝ) :
    ∫ μ, g μ ∂measureEnnrealDef p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : measureEnnrealDef p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem integral_of_nnreal_lem_3 (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * nnreal_aux_2 k f μ ∂measureEnnrealDef p) -
        (k : ℝ) ^ 2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ) ^ 2 ∂measureEnnrealDef p + ∫ μ, ((f - nnreal_aux_2 k f) μ : ℝ) ^ 2 ∂measureEnnrealDef p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (nnreal_aux_2 k f μ : ℝ) - f μ) := by
  have he := of_nnreal_lem_131 k hf
  have hr := of_nnreal_lem_144 k hf
  have h0 := aux_sym_4249.AuxNs4096.AuxStruct177.aux_eq_zero_lem_885 (p := p)
  have aux_sym_7635 : Integrable (fun μ => (f μ : ℝ) * nnreal_aux_2 k f μ) (measureEnnrealDef p) := AuxNs5099.aux_sym_75 hf he h0
  have aux_sym_4725 : Integrable (fun μ => (nnreal_aux_2 k f μ : ℝ) ^ 2) (measureEnnrealDef p) := by
    simpa [sq] using AuxNs5099.aux_sym_75 he he h0
  have aux_sym_5959 : Integrable (fun μ => ((f - nnreal_aux_2 k f) μ : ℝ) ^ 2) (measureEnnrealDef p) := by
    simpa [sq] using AuxNs5099.aux_sym_75 hr hr h0
  rw [← integral_add aux_sym_4725 aux_sym_5959, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have aux_sym_7167 : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * nnreal_aux_2 k f a))) (measureEnnrealDef p) :=
    (aux_sym_7635.const_mul _).const_mul _
  have aux_sym_4350 : Integrable (fun a => (k : ℝ) ^ 2 * ((nnreal_aux_2 k f a : ℝ) ^ 2 + ((f - nnreal_aux_2 k f) a : ℝ) ^ 2))
      (measureEnnrealDef p) := (aux_sym_4725.add aux_sym_5959).const_mul _
  rw [← integral_sub aux_sym_7167 aux_sym_4350, integral_eq_lem_92, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - nnreal_aux_2 k f) μ : ℝ) = f μ - nnreal_aux_2 k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (aux_sym_9584 k f μ)]
  simp only [hsub]
  have aux_sym_8526 := of_nnreal_lem_388 k f hμ0
  field_simp
  linear_combination aux_sym_8526

end aux_sym_9833.AuxNs5807
