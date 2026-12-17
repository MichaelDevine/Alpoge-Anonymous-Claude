module

public import Proofs.Integration.IntegralZmodPrime3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem eq_of_nnreal_lem_16 (hW : auxDef_5356) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    aux_sym_23 p γ = γ := by
  funext μ
  unfold aux_sym_23
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem integral_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂aux_sym_1256.measureEnnrealDef p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : aux_sym_1256.measureEnnrealDef p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem integral_eq_lem_28 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem integral_eq_lem_61 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

theorem eq_of_prime_nnreal_lem_6 (hW : auxDef_5356) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, AuxNs5949 n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumDef_93 p n b = nnrealSumDef_18 n b ∧ primeNnrealSumDef p n b = nnrealSumDef_11 n b := by
  have hc : ∀ α m, aux_sym_23 p (b α m) = b α m := fun α m => eq_of_nnreal_lem_16 hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold sumDef_93 nnrealSumDef_18 Cone.aux_decl_156 integralNnrealFinsetDef
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, aux_sym_4249.AuxNs4096.integralPrimeNnrealDef, integral_eq_of_prime_lem_3]
    refine integral_eq_lem_28 fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold primeNnrealSumDef nnrealSumDef_11 Cone.aux_sym_127 integralNnrealFinsetDef_3
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, aux_sym_4249.AuxNs4096.integralPrimeNnrealDef_3, integral_eq_of_prime_lem_3]
    refine integral_eq_lem_28 fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem eq_of_prime_nnreal_lem_4 (hW : auxDef_5356) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : AuxNs5949 n a)
    (hc : AuxNs5949 n c) (aux_sym_10975 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    nnrealFinsetSumDef_4 p n a c = integralNnrealFinsetDef_2 n a c := by
  unfold nnrealFinsetSumDef_4 integralNnrealFinsetDef_2
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine integral_eq_lem_61 fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (aux_sym_10975 m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end aux_sym_9833
