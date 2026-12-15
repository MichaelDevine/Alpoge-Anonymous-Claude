module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
import Proofs.ConvexMeasure.ConvexMeasureNs1680TendstoIntegralEq
import Proofs.ConvexMeasure.ConvexMeasureNs1680CardNormProd
import Proofs.ConvexMeasure.ConvexMeasureNs1680MomentsConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

def ConvexMeasureNs1854.ConvexMeasureNs1206 (W : ℕ → ConvexMeasureNs1854) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def ConvexMeasureNs1854.schemes_curves_eq_lem_2 (W : ConvexMeasureNs1854) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section CoreArithmeticNs1810
open ProbabilityTheory ConvexMeasureNs1680
variable (W : ConvexMeasureNs1854) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem convex_measure_eq_of_measurable_sum_lem : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem convex_measure_eq_lem_6532 : IsProbabilityMeasure (W.schemes_curves_eq_lem_2 μ) := by
  unfold ConvexMeasureNs1854.schemes_curves_eq_lem_2
  infer_instance

private theorem measurable_prod_mem_lem (h2 : MemLp id 2 μ) : MemLp id 2 (W.schemes_curves_eq_lem_2 μ) := by
  rw [ConvexMeasureNs1854.schemes_curves_eq_lem_2, memLp_map_measure_iff aestronglyMeasurable_id (convex_measure_eq_of_measurable_sum_lem W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem prod_mem_lem_330 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.schemes_curves_eq_lem_2 μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, ConvexMeasureNs1854.schemes_curves_eq_lem_2,
    integral_map (convex_measure_eq_of_measurable_sum_lem W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem integral_eq_zero_lem_14 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem integral_eq_lem_204 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.schemes_curves_eq_lem_2 μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (integral_eq_lem_460 h2 L).const_mul _
  have h_eq_hyp_8354 : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      integral_eq_zero_lem_14 h2 h0, mul_zero]
  have h_step_hyp_20834 : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) h_eq_hyp_8354, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (integral_eq_zero_lem_14 h2 h0 L)] at h_step_hyp_20834
  rw [ConvexMeasureNs1854.schemes_curves_eq_lem_2, integral_map (convex_measure_eq_of_measurable_sum_lem W).aemeasurable (by fun_prop), ← h_step_hyp_20834]
  simp

private theorem tendsto_integral_eq_lem_14 {W : ℕ → ConvexMeasureNs1854} (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).schemes_curves_eq_lem_2 μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (integral_eq_lem_460 h2 L)
  have h_le_hyp_4022 : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), integral_eq_zero_lem_14 h2 h0]
  have ho := integral_eq_lem_342 (μ.map L) hL2 h_le_hyp_4022
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [prod_mem_lem_330] using tendsto_prod_mem_of_norm_abs_lem (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end CoreArithmeticNs1810

theorem ConvexMeasureNs1854.ConvexMeasureNs1206.cont_tendsto_le_of_integral_lem {W : ℕ → ConvexMeasureNs1854} (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).schemes_curves_eq_lem_2 μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := ConvexMeasureNs1680.convex_measure_eq_lem_6506 fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (ConvexMeasureNs1680.integral_eq_lem_478 h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).schemes_curves_eq_lem_2 μ) := convex_measure_eq_lem_6532 (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).schemes_curves_eq_lem_2 μ) L) atTop
      (𝓝 (charFunDual (ConvexMeasureNs1680.convexMeasureDef_62 p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (ConvexMeasureNs1680.deriv_eq_of_mvpoly_poly_lem_28 L z)),
        ConvexMeasureNs1680.integral_eq_lem_478 h2, ← hp, ← hq, ← hr]
      ring
    rw [ConvexMeasureNs1680.convex_measure_eq_lem_4302, hQ]
    exact tendsto_integral_eq_lem_14 hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).schemes_curves_eq_lem_2 μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).schemes_curves_eq_lem_2 μ = ∫ z, z.1 ^ 2 ∂μ :=
      integral_eq_lem_204 (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).schemes_curves_eq_lem_2 μ = ∫ z, z.2 ^ 2 ∂μ :=
      integral_eq_lem_204 (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact ConvexMeasureNs1680.integral_le_of_cont_norm_lem (measurable_prod_mem_lem (W i) h2) hf hC
  rw [← ConvexMeasureNs1680.integral_eq_of_cont_lem_6 p q r hf]
  exact ConvexMeasureNs1680.tendsto_integral_eq_of_cont_lem_4 (ConvexMeasureNs1680.tendsto_integral_eq_lem_10 hchar) hf
    (fun i => ConvexMeasureNs1680.convex_measure_prop_of_cont_norm_lem (measurable_prod_mem_lem (W i) h2) hf hC)
    (ConvexMeasureNs1680.convex_measure_prop_of_cont_norm_lem (ConvexMeasureNs1680.cont_integral_eq_lem p q r) hf hC) hbound

end PlacedTensorLiouville
