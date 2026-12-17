module
public import Proofs.Measure.MeasurableMeasureIntegrable153

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem integral_finset_le_lem_5 (hW : auxDef_5356) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (auxDef_11240 n U A C q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U q.2)) (aux_sym_9676 (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := by
  have : IsFiniteMeasure (measureEnnrealDef p) := by
    constructor
    unfold measureEnnrealDef
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
          setLIntegral_mono' measurableSet_Ico fun a ha => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
      _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ico]
  obtain ⟨h_step_14736, aux_sym_6465, hUc, h_step_35108, -⟩ := hU
  have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => hUc ▸ Set.subset_iUnion U i
  have h_step_17515 : ∀ i, ∃ M : ℝ, ∀ μ ∈ U i, 0 < μ ∧ μ ≤ M := by
    intro i
    obtain ⟨lo, hlo, hsub⟩ := h_step_35108 i
    exact ⟨(1 + δ') * lo, fun μ hμ => ⟨lt_of_lt_of_le hlo (hsub hμ).1, (hsub hμ).2⟩⟩
  obtain ⟨h_step_5902, ⟨aux_sym_4949, hBA⟩, -, -⟩ := hA
  obtain ⟨aux_sym_10051, ⟨aux_sym_8415, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (measureEnnrealDef p) := by
    intro m i
    obtain ⟨M, hM⟩ := h_step_17515 i
    refine (integrable_const (((aux_sym_4949 : ℝ) + aux_sym_8415) * M)).mono'
      (((h_step_5902 m).coe_nnreal_real.sub (aux_sym_10051 m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (h_step_14736 i) fun μ hμ => ?_)
    obtain ⟨hμ0, h_step_40861⟩ := hM μ hμ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0]
    have h1 : |(A m μ : ℝ) - C m μ| ≤ (aux_sym_4949 : ℝ) + aux_sym_8415 := by
      rw [abs_le]
      have a1 : (A m μ : ℝ) ≤ aux_sym_4949 := NNReal.coe_le_coe.2 (hBA m μ)
      have a2 : (C m μ : ℝ) ≤ aux_sym_8415 := NNReal.coe_le_coe.2 (hBC m μ)
      have a3 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have aux_sym_6438 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      constructor <;> linarith
    exact mul_le_mul h1 h_step_40861 hμ0.le (by positivity)
  have h_step_19583 : ∀ m ∈ Finset.range n, ∀ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U i)) (aux_sym_9676 (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold integralPrimeNnrealDef
    rw [← integral_const_mul, ← integral_indicator (h_step_14736 i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (h_step_14736 i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos := ((h_step_17515 i).choose_spec μ hμ).1
        rw [Set.indicator_of_mem hμ]
        simp only [aux_sym_9676, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (auxDef_11240 n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (aux_le_lem_10612 (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (auxDef_11240 n U A C m i : ℝ) * (μ * μ) = (auxDef_11240 n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  calc ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (auxDef_11240 n U A C q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U q.2)) (aux_sym_9676 (U q.2))
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ∫ μ in U q.2, ((A q.1 μ : ℝ) - C q.1 μ) * μ ∂measureEnnrealDef p :=
        Finset.sum_le_sum fun q hq => h_step_19583 q.1 (Finset.mem_product.1 hq).1 q.2
    _ = ∑ m ∈ Finset.range n, ∑ i, ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := Finset.sum_product _ _ _
    _ = ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_iUnion_fintype h_step_14736 aux_sym_6465 fun i => hgi m i, hUc]

end aux_sym_9833.Cone.AuxNs2527
