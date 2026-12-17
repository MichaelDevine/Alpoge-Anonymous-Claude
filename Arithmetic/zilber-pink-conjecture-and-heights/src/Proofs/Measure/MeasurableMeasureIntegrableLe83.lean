module
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasureIntegralPrimeEqZero4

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

theorem le_of_measurable_nnreal_lem_2 (hW : auxDef_5356) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (aux_sym_5513 : 0 ≤ δ') {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
      ∑ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9676 (U i)) +
        δ' * (B * p * (measureEnnrealDef p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (measureEnnrealDef p) := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555
  obtain ⟨h_step_14736, aux_sym_6465, hUc, -, h_step_35147⟩ := hU
  have h_step_41930 : aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_step_11012 : MeasurableSet (aux_decl_165 p) := by rw [h_step_41930]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
  have h_step_26491 : ∀ (γ : ℝ → ℝ≥0) μ, aux_sym_9833.aux_sym_23 p γ μ ≤ γ μ := by
    intro γ μ
    unfold aux_sym_9833.aux_sym_23
    by_cases h : μ ∈ aux_decl_165 p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have aux_sym_2022 : ∀ i μ, (aux_sym_9676 (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold aux_sym_9676
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [h_step_41930] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have aux_sym_9945 : Measurable fun μ => (aux_sym_9833.aux_sym_23 p g μ : ℝ) := (hg.indicator h_step_11012).coe_nnreal_real
  have h_step_46394 : Measurable fun μ => (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_step_11012).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (aux_sym_9676 (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_step_14736 i)).coe_nnreal_real
  have iL : Integrable (fun μ => (aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ)) (measureEnnrealDef p) := by
    refine (integrable_const ((B : ℝ) * aux_sym_4949)).mono' (aux_sym_9945.mul h_step_46394).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (aux_sym_9833.aux_sym_23 p g μ : ℝ) ≤ B := by exact_mod_cast (h_step_26491 g μ).trans (hB μ)
    have h2 : (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ) ≤ aux_sym_4949 := by
      exact_mod_cast (h_step_26491 _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9676 (U i) μ : ℝ)) (measureEnnrealDef p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (aux_sym_9945.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (aux_sym_9833.aux_sym_23 p g μ : ℝ) ≤ B := by exact_mod_cast (h_step_26491 g μ).trans (hB μ)
    exact mul_le_mul h1 (aux_sym_2022 i μ) (by positivity) (by positivity)
  have key : ∀ μ, (aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ) ≤
      ∑ i, (auxDef_11240 n U A C m i : ℝ) * ((aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9676 (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [h_step_41930] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (auxDef_11240 n U A C m j : ℝ) * ((aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9676 (U j) μ : ℝ)) =
          (auxDef_11240 n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, aux_sym_9676, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (aux_sym_6465 hj) h hi
          simp only [aux_sym_9676, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (auxDef_11240 n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [auxDef_11240, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [h_step_41930] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have h_step_35830 := (hAC m x hxI).1
        have ho := h_step_35147 (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [nnrealIndicatorDef_7, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub h_step_35830, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((auxDef_11240 n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp aux_sym_5513
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((auxDef_11240 n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (auxDef_11240 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (auxDef_11240 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : aux_sym_9833.aux_sym_23 p g μ = 0 := by simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg aux_sym_5513 (by positivity)
  have aux_sym_6936 : Integrable (fun μ => ∑ i, (auxDef_11240 n U A C m i : ℝ) *
      ((aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9676 (U i) μ : ℝ))) (measureEnnrealDef p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold integralPrimeNnrealDef
  calc ∫ μ, (aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ) ∂measureEnnrealDef p
      ≤ ∫ μ, (∑ i, (auxDef_11240 n U A C m i : ℝ) * ((aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9676 (U i) μ : ℝ)) +
          δ' * (B * p)) ∂measureEnnrealDef p := integral_mono iL (aux_sym_6936.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add aux_sym_6936 (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end aux_sym_9833.Cone.AuxNs2527
