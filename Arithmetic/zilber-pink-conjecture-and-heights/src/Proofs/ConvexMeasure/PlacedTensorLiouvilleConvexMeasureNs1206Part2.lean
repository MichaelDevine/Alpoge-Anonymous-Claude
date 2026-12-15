module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
import Proofs.ConvexMeasure.ConvexMeasureNs1680TendstoIntegralEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1680CardNormProdPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1680MomentsConvexMeasureEqPart2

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

private theorem convex_measure_eq_lem_6532 : IsProbabilityMeasure (W.schemes_curves_eq_lem_2 μ) :=
  (Measure.isProbabilityMeasure_map_iff (convex_measure_eq_of_measurable_sum_lem W).aemeasurable).2 inferInstance

private theorem measurable_prod_mem_lem (h2 : MemLp id 2 μ) : MemLp id 2 (W.schemes_curves_eq_lem_2 μ) := by
  rw [ConvexMeasureNs1854.schemes_curves_eq_lem_2, memLp_map_measure_iff aestronglyMeasurable_id (convex_measure_eq_of_measurable_sum_lem W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem prod_mem_lem_330 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.schemes_curves_eq_lem_2 μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, ConvexMeasureNs1854.schemes_curves_eq_lem_2, integral_map (convex_measure_eq_of_measurable_sum_lem W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem integral_eq_zero_lem_14 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem integral_eq_lem_204 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.schemes_curves_eq_lem_2 μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := convex_measure_eq_of_measurable_sum_lem W
  have hL : Measurable L := L.continuous.measurable
  have := convex_measure_eq_lem_6532 W (μ := μ)
  have h_deriv_hyp_28 : ∫ z, z ∂W.schemes_curves_eq_lem_2 μ = 0 := by
    rw [ConvexMeasureNs1854.schemes_curves_eq_lem_2, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have h_finrank_le_hyp_28 : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have h_step_hyp_20834 : Var[L; W.schemes_curves_eq_lem_2 μ] = Var[L; μ] := by
    rw [ConvexMeasureNs1854.schemes_curves_eq_lem_2, variance_map hL.aemeasurable hS.aemeasurable, h_finrank_le_hyp_28,
      variance_sum_pi fun c : W.s => (integral_eq_lem_460 h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (integral_eq_zero_lem_14 (measurable_prod_mem_lem W h2) h_deriv_hyp_28 L),
    variance_of_integral_eq_zero hL.aemeasurable (integral_eq_zero_lem_14 h2 h0 L)] at h_step_hyp_20834
  simpa using h_step_hyp_20834

private theorem tendsto_integral_eq_lem_14 {W : ℕ → ConvexMeasureNs1854} (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).schemes_curves_eq_lem_2 μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have h_ne_zero_hyp_1294 : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (integral_eq_lem_460 h2 L)
  have h_mem_hyp_3320 : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (integral_eq_zero_lem_14 h2 h0 L)
  have core_arithmetic_eq_lem_15176 : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [prod_mem_lem_330]
  rw [← core_arithmetic_eq_lem_15176]
  exact tendsto_prod_mem_of_norm_abs_lem (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (integral_eq_lem_342 _ h_ne_zero_hyp_1294 h_mem_hyp_3320)

end CoreArithmeticNs1810

theorem ConvexMeasureNs1854.ConvexMeasureNs1206.cont_tendsto_le_of_integral_lem {W : ℕ → ConvexMeasureNs1854} (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).schemes_curves_eq_lem_2 μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := ConvexMeasureNs1680.convex_measure_eq_lem_6506 fun s t => by
    rw [← ConvexMeasureNs1680.integral_eq_lem_478 h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => convex_measure_eq_lem_6532 (W i) (μ := μ)
  have h_step_hyp_60696 : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [ConvexMeasureNs1680.deriv_eq_of_mvpoly_poly_lem_28 L z],
      ConvexMeasureNs1680.integral_eq_lem_478 h2, ← hp, ← hpq, ← hqr]
    ring
  have h_integral_hyp_28 := ConvexMeasureNs1680.tendsto_integral_eq_lem_10 (ν := fun i => (W i).schemes_curves_eq_lem_2 μ)
    (h_step_hyp_23374 := ConvexMeasureNs1680.convexMeasureDef_62 p q r) fun L => by
      rw [ConvexMeasureNs1680.convex_measure_eq_lem_4302, ← h_step_hyp_60696 L]
      exact tendsto_integral_eq_lem_14 hW h2 h0 L
  rw [← ConvexMeasureNs1680.integral_eq_of_cont_lem_6 p q r hf]
  refine ConvexMeasureNs1680.tendsto_integral_eq_of_cont_lem_4 h_integral_hyp_28 hf
    (fun i => ConvexMeasureNs1680.convex_measure_prop_of_cont_norm_lem (measurable_prod_mem_lem (W i) h2) hf hC)
    (ConvexMeasureNs1680.convex_measure_prop_of_cont_norm_lem (ConvexMeasureNs1680.cont_integral_eq_lem p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := integral_eq_lem_204 (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := integral_eq_lem_204 (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using ConvexMeasureNs1680.integral_le_of_cont_norm_lem (measurable_prod_mem_lem (W i) h2) hf hC

end PlacedTensorLiouville
