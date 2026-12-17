module

public import Proofs.General.AuxModule28
import Proofs.Measure.MeasurableMeasureIntegral3
import Proofs.Measure.MeasureIntegralComplexLe5
import Proofs.Measure.MeasureIntegrableIntegralEq21

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

def AuxNs5728.AuxNs3805 (W : ℕ → AuxNs5728) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def AuxNs5728.aux_decl_3 (W : AuxNs5728) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section aux_sym_4778
open ProbabilityTheory AuxNs5241
variable (W : AuxNs5728) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem measurable_sum_lem : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem aux_lem_28341 : IsProbabilityMeasure (W.aux_decl_3 μ) := by
  unfold AuxNs5728.aux_decl_3
  infer_instance

private theorem aux_lem_10232 (h2 : MemLp id 2 μ) : MemLp id 2 (W.aux_decl_3 μ) := by
  rw [AuxNs5728.aux_decl_3, memLp_map_measure_iff aestronglyMeasurable_id (measurable_sum_lem W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem prod_eq_lem_137 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.aux_decl_3 μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, AuxNs5728.aux_decl_3,
    integral_map (measurable_sum_lem W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem integral_eq_zero_lem_4 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem integral_eq_lem_56 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.aux_decl_3 μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (aux_lem_32062 h2 L).const_mul _
  have h_step_47938 : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      integral_eq_zero_lem_4 h2 h0, mul_zero]
  have h_step_18435 : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) h_step_47938, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (integral_eq_zero_lem_4 h2 h0 L)] at h_step_18435
  rw [AuxNs5728.aux_decl_3, integral_map (measurable_sum_lem W).aemeasurable (by fun_prop), ← h_step_18435]
  simp

private theorem integral_complex_lem_25 {W : ℕ → AuxNs5728} (hW : AuxNs5728.AuxNs3805 W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).aux_decl_3 μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (aux_lem_32062 h2 L)
  have h_step_14704 : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), integral_eq_zero_lem_4 h2 h0]
  have ho := integral_nhds_of_measure_lem (μ.map L) hL2 h_step_14704
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [prod_eq_lem_137] using tendsto_nhds_mem_of_complex_lem_2 (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end aux_sym_4778

theorem AuxNs5728.AuxNs3805.integral_tendsto_le_of_measure_lem {W : ℕ → AuxNs5728} (hW : AuxNs5728.AuxNs3805 W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).aux_decl_3 μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := AuxNs5241.aux_eq_lem_14082 fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (AuxNs5241.integral_lem_25 h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).aux_decl_3 μ) := aux_lem_28341 (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).aux_decl_3 μ) L) atTop
      (𝓝 (charFunDual (AuxNs5241.measureProdDef p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (AuxNs5241.aux_eq_lem_2689 L z)),
        AuxNs5241.integral_lem_25 h2, ← hp, ← hq, ← hr]
      ring
    rw [AuxNs5241.aux_lem_19113, hQ]
    exact integral_complex_lem_25 hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).aux_decl_3 μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).aux_decl_3 μ = ∫ z, z.1 ^ 2 ∂μ :=
      integral_eq_lem_56 (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).aux_decl_3 μ = ∫ z, z.2 ^ 2 ∂μ :=
      integral_eq_lem_56 (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact AuxNs5241.integral_le_of_continuous_norm_lem (aux_lem_10232 (W i) h2) hf hC
  rw [← AuxNs5241.integral_prod_of_continuous_lem p q r hf]
  exact AuxNs5241.integral_tendsto_of_measure_lem (AuxNs5241.integral_tendsto_lem_5 hchar) hf
    (fun i => AuxNs5241.of_continuous_norm_lem (aux_lem_10232 (W i) h2) hf hC)
    (AuxNs5241.of_continuous_norm_lem (AuxNs5241.aux_lem_23326 p q r) hf hC) hbound

end aux_sym_4249
