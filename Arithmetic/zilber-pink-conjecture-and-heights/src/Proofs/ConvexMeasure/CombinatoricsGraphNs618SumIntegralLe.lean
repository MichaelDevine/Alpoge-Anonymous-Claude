module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem sum_integral_le_lem_14 (hW : IsConvexMeasureIffPred8) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U q.2)) (artinGaloisDef_1432 (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := by
  have : IsFiniteMeasure (zmodDef_38 p) := by
    constructor
    unfold zmodDef_38
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
          setLIntegral_mono' measurableSet_Ico fun a ha => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
      _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ico]
  obtain ⟨h_step_hyp_16730, prop_fld_1338, hUc, h_step_hyp_39754, -⟩ := hU
  have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => hUc ▸ Set.subset_iUnion U i
  have h_lt_hyp_678 : ∀ i, ∃ M : ℝ, ∀ μ ∈ U i, 0 < μ ∧ μ ≤ M := by
    intro i
    obtain ⟨lo, hlo, hsub⟩ := h_step_hyp_39754 i
    exact ⟨(1 + δ') * lo, fun μ hμ => ⟨lt_of_lt_of_le hlo (hsub hμ).1, (hsub hμ).2⟩⟩
  obtain ⟨h_measurable_hyp_14, ⟨core_arithmetic_mem_lem_582, hBA⟩, -, -⟩ := hA
  obtain ⟨prop_fld_2190, ⟨IsMatrixPrimeNormExistsPred4, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (zmodDef_38 p) := by
    intro m i
    obtain ⟨M, hM⟩ := h_lt_hyp_678 i
    refine (integrable_const (((core_arithmetic_mem_lem_582 : ℝ) + IsMatrixPrimeNormExistsPred4) * M)).mono'
      (((h_measurable_hyp_14 m).coe_nnreal_real.sub (prop_fld_2190 m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (h_step_hyp_16730 i) fun μ hμ => ?_)
    obtain ⟨hμ0, h_ne_zero_hyp_1484⟩ := hM μ hμ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0]
    have h1 : |(A m μ : ℝ) - C m μ| ≤ (core_arithmetic_mem_lem_582 : ℝ) + IsMatrixPrimeNormExistsPred4 := by
      rw [abs_le]
      have a1 : (A m μ : ℝ) ≤ core_arithmetic_mem_lem_582 := NNReal.coe_le_coe.2 (hBA m μ)
      have a2 : (C m μ : ℝ) ≤ IsMatrixPrimeNormExistsPred4 := NNReal.coe_le_coe.2 (hBC m μ)
      have a3 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have polynomial_rings_le_lem_1128 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      constructor <;> linarith
    exact mul_le_mul h1 h_ne_zero_hyp_1484 hμ0.le (by positivity)
  have h_step_hyp_22144 : ∀ m ∈ Finset.range n, ∀ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U i)) (artinGaloisDef_1432 (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold primeIntegralPrimeDef
    rw [← integral_const_mul, ← integral_indicator (h_step_hyp_16730 i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (h_step_hyp_16730 i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos := ((h_lt_hyp_678 i).choose_spec μ hμ).1
        rw [Set.indicator_of_mem hμ]
        simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (matrixLinearDef_1294 n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (convex_measure_le_lem_4332 (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (matrixLinearDef_1294 n U A C m i : ℝ) * (μ * μ) = (matrixLinearDef_1294 n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  calc ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U q.2)) (artinGaloisDef_1432 (U q.2))
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ∫ μ in U q.2, ((A q.1 μ : ℝ) - C q.1 μ) * μ ∂zmodDef_38 p :=
        Finset.sum_le_sum fun q hq => h_step_hyp_22144 q.1 (Finset.mem_product.1 hq).1 q.2
    _ = ∑ m ∈ Finset.range n, ∑ i, ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := Finset.sum_product _ _ _
    _ = ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_iUnion_fintype h_step_hyp_16730 prop_fld_1338 fun i => hgi m i, hUc]

end AnalyticZeroFree.Cone.ConvexMeasureNs794
