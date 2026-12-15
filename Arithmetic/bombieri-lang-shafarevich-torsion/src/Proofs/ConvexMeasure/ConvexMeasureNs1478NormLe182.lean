import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1478

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma norm_le_lem_182 (c : ℂ) (V : Space2 N) : matrixNormSumDef (c • V) = ‖c‖ ^ 2 * matrixNormSumDef V := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma convex_measure_eq_lem_4130 (W V : Space2 N) : matrixNormSumDef (W + V) + matrixNormSumDef (W - V) = 2 * matrixNormSumDef W + 2 * matrixNormSumDef V := by
  simp only [matrixNormSumDef, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma norm_eq_lem_346 (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem polynomial_rings_eq_lem_1604 (y V : Space2 N) (c : ℂ) : matrixNormDef y (c • V) = ‖c‖ ^ 2 * matrixNormDef y V := by
  simp only [matrixNormDef, norm_le_lem_182, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma convex_measure_eq_lem_2436 (y W V : Space2 N) :
    matrixNormDef y (W + V) + matrixNormDef y (W - V) = 2 * matrixNormDef y W + 2 * matrixNormDef y V := by
  have hn := convex_measure_eq_lem_4130 W V
  have hd := norm_eq_lem_346 (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [matrixNormDef, div_eq_mul_inv]
  linear_combination (matrixNormSumDef y * (matrixNormSumDef y ^ 2)⁻¹) * hn - (matrixNormSumDef y ^ 2)⁻¹ * hd

private lemma cont_eq_lem_144 (y : Space2 N) : Continuous fun V : Space2 N => matrixNormDef y V := by
  unfold matrixNormDef matrixNormSumDef
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma convex_measure_eq_lem_1028 (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem integrable_eq_lem_46 (y W U : Space2 N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => matrixNormDef y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => matrixNormDef y (W + t • U)) 0 s = matrixNormDef y W + s ^ 2 * matrixNormDef y U := by
  set f : ℂ → ℝ := fun t => matrixNormDef y (W + t • U) with hf
  have hcont : Continuous f := (cont_eq_lem_144 y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * matrixNormDef y W + 2 * s ^ 2 * matrixNormDef y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have primeSpectrumIdealPrimeDef : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = matrixNormDef y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [convex_measure_eq_lem_2436, polynomial_rings_eq_lem_1604, primeSpectrumIdealPrimeDef, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    convex_measure_eq_lem_1028 f s] at hsum
  linarith

theorem convex_measure_le_of_integrable_abs_lem {y W U : Space2 N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (h_eq_hyp_1620 : ∀ t ∈ sphere (0 : ℂ) |s|, matrixNormDef y (W + t • U) - c t - ε * e t ≤ G + θ)
    (h_le_hyp_1714 : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (h_le_hyp_3332 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    matrixNormDef y W + s ^ 2 * matrixNormDef y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, h_sum_hyp_46⟩ := integrable_eq_lem_46 y W U s
  have h_integrable_hyp_54 : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => matrixNormDef y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => matrixNormDef y (W + t • U) - c t - ε * e t) 0 s := hfc.sub h_integrable_hyp_54
  have hle := Real.circleAverage_mono_on_of_le_circle hg h_eq_hyp_1620
  rw [Real.circleAverage_fun_sub hfc h_integrable_hyp_54, Real.circleAverage_fun_sub hf hc, h_sum_hyp_46] at hle
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at hle
  have := mul_le_mul_of_nonneg_left h_le_hyp_3332 hε
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1478
