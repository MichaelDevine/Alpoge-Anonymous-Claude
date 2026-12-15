module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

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

theorem sum_le_of_measurable_lem (hW : IsConvexMeasureIffPred8) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (prop_fld_1140 : 0 ≤ δ') {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
      ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (artinGaloisDef_1432 (U i)) +
        δ' * (B * p * (zmodDef_38 p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (zmodDef_38 p) := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem
  obtain ⟨h_step_hyp_16730, prop_fld_1338, hUc, -, h_step_hyp_39804⟩ := hU
  have h_step_hyp_47430 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_measurable_hyp_32 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [h_step_hyp_47430]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
  have h_eq_hyp_4572 : ∀ (γ : ℝ → ℝ≥0) μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ μ ≤ γ μ := by
    intro γ μ
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    by_cases h : μ ∈ matrix_linear_eq_lem_80 p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have val_fld_1074 : ∀ i μ, (artinGaloisDef_1432 (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold artinGaloisDef_1432
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [h_step_hyp_47430] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have coreArithmeticDef_2634 : Measurable fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) := (hg.indicator h_measurable_hyp_32).coe_nnreal_real
  have h_measurable_hyp_100 : Measurable fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_measurable_hyp_32).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (artinGaloisDef_1432 (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_step_hyp_16730 i)).coe_nnreal_real
  have iL : Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ)) (zmodDef_38 p) := by
    refine (integrable_const ((B : ℝ) * core_arithmetic_mem_lem_582)).mono' (coreArithmeticDef_2634.mul h_measurable_hyp_100).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) ≤ B := by exact_mod_cast (h_eq_hyp_4572 g μ).trans (hB μ)
    have h2 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ) ≤ core_arithmetic_mem_lem_582 := by
      exact_mod_cast (h_eq_hyp_4572 _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (artinGaloisDef_1432 (U i) μ : ℝ)) (zmodDef_38 p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (coreArithmeticDef_2634.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) ≤ B := by exact_mod_cast (h_eq_hyp_4572 g μ).trans (hB μ)
    exact mul_le_mul h1 (val_fld_1074 i μ) (by positivity) (by positivity)
  have key : ∀ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ) ≤
      ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (artinGaloisDef_1432 (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [h_step_hyp_47430] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (matrixLinearDef_1294 n U A C m j : ℝ) * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (artinGaloisDef_1432 (U j) μ : ℝ)) =
          (matrixLinearDef_1294 n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, artinGaloisDef_1432, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (prop_fld_1338 hj) h hi
          simp only [artinGaloisDef_1432, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (matrixLinearDef_1294 n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [matrixLinearDef_1294, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [h_step_hyp_47430] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have h_eq_hyp_6224 := (hAC m x hxI).1
        have ho := h_step_hyp_39804 (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [zmodDef_194, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub h_eq_hyp_6224, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((matrixLinearDef_1294 n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp prop_fld_1140
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((matrixLinearDef_1294 n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (matrixLinearDef_1294 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (matrixLinearDef_1294 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ = 0 := by simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg prop_fld_1140 (by positivity)
  have matrixLinearDef_988 : Integrable (fun μ => ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) *
      ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (artinGaloisDef_1432 (U i) μ : ℝ))) (zmodDef_38 p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold primeIntegralPrimeDef
  calc ∫ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ) ∂zmodDef_38 p
      ≤ ∫ μ, (∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (artinGaloisDef_1432 (U i) μ : ℝ)) +
          δ' * (B * p)) ∂zmodDef_38 p := integral_mono iL (matrixLinearDef_988.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add matrixLinearDef_988 (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end AnalyticZeroFree.Cone.ConvexMeasureNs794
