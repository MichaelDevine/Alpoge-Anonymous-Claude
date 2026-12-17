module
public import Proofs.General.AuxModule28
import Proofs.Measure.MeasurableMeasureIntegral73
import Proofs.Measure.MeasureIntegralComplexLe15
import Proofs.Measure.MeasureIntegrableIntegralEq69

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

private theorem aux_lem_28341 : IsProbabilityMeasure (W.aux_decl_3 μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sum_lem W).aemeasurable).2 inferInstance

private theorem aux_lem_10232 (h2 : MemLp id 2 μ) : MemLp id 2 (W.aux_decl_3 μ) := by
  rw [AuxNs5728.aux_decl_3, memLp_map_measure_iff aestronglyMeasurable_id (measurable_sum_lem W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem prod_eq_lem_137 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.aux_decl_3 μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, AuxNs5728.aux_decl_3, integral_map (measurable_sum_lem W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem integral_eq_zero_lem_4 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem integral_eq_lem_56 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.aux_decl_3 μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := measurable_sum_lem W
  have hL : Measurable L := L.continuous.measurable
  have := aux_lem_28341 W (μ := μ)
  have h_step_51736 : ∫ z, z ∂W.aux_decl_3 μ = 0 := by
    rw [AuxNs5728.aux_decl_3, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have h_step_8232 : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have h_step_18435 : Var[L; W.aux_decl_3 μ] = Var[L; μ] := by
    rw [AuxNs5728.aux_decl_3, variance_map hL.aemeasurable hS.aemeasurable, h_step_8232,
      variance_sum_pi fun c : W.s => (aux_lem_32062 h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (integral_eq_zero_lem_4 (aux_lem_10232 W h2) h_step_51736 L),
    variance_of_integral_eq_zero hL.aemeasurable (integral_eq_zero_lem_4 h2 h0 L)] at h_step_18435
  simpa using h_step_18435

private theorem integral_complex_lem_25 {W : ℕ → AuxNs5728} (hW : AuxNs5728.AuxNs3805 W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).aux_decl_3 μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have h_step_36067 : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (aux_lem_32062 h2 L)
  have h_step_43243 : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (integral_eq_zero_lem_4 h2 h0 L)
  have aux_sym_6589 : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [prod_eq_lem_137]
  rw [← aux_sym_6589]
  exact tendsto_nhds_mem_of_complex_lem_2 (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (integral_nhds_of_measure_lem _ h_step_36067 h_step_43243)

end aux_sym_4778

theorem AuxNs5728.AuxNs3805.integral_tendsto_le_of_measure_lem {W : ℕ → AuxNs5728} (hW : AuxNs5728.AuxNs3805 W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).aux_decl_3 μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := AuxNs5241.aux_eq_lem_14082 fun s t => by
    rw [← AuxNs5241.integral_lem_25 h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => aux_lem_28341 (W i) (μ := μ)
  have h_step_53725 : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [AuxNs5241.aux_eq_lem_2689 L z],
      AuxNs5241.integral_lem_25 h2, ← hp, ← hpq, ← hqr]
    ring
  have h_step_27722 := AuxNs5241.integral_tendsto_lem_5 (ν := fun i => (W i).aux_decl_3 μ)
    (h_step_20693 := AuxNs5241.measureProdDef p q r) fun L => by
      rw [AuxNs5241.aux_lem_19113, ← h_step_53725 L]
      exact integral_complex_lem_25 hW h2 h0 L
  rw [← AuxNs5241.integral_prod_of_continuous_lem p q r hf]
  refine AuxNs5241.integral_tendsto_of_measure_lem h_step_27722 hf
    (fun i => AuxNs5241.of_continuous_norm_lem (aux_lem_10232 (W i) h2) hf hC)
    (AuxNs5241.of_continuous_norm_lem (AuxNs5241.aux_lem_23326 p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := integral_eq_lem_56 (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := integral_eq_lem_56 (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using AuxNs5241.integral_le_of_continuous_norm_lem (aux_lem_10232 (W i) h2) hf hC

end aux_sym_4249
