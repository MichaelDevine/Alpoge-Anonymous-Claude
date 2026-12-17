import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMatrixNs35

open aux_sym_5167.AuxNs5459

variable {N n : ℕ}

private lemma aux_eq_lem_2454 (c : ℂ) (V : AuxStruct22 N) : aux_sym_1914 (c • V) = ‖c‖ ^ 2 * aux_sym_1914 V := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma aux_eq_lem_9091 (W V : AuxStruct22 N) : aux_sym_1914 (W + V) + aux_sym_1914 (W - V) = 2 * aux_sym_1914 W + 2 * aux_sym_1914 V := by
  simp only [aux_sym_1914, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma norm_eq_of_complex_lem_35 (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem eq_of_complex_lem_241 (y V : AuxStruct22 N) (c : ℂ) : aux_decl_566 y (c • V) = ‖c‖ ^ 2 * aux_decl_566 y V := by
  simp only [aux_decl_566, aux_eq_lem_2454, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma aux_eq_lem_5340 (y W V : AuxStruct22 N) :
    aux_decl_566 y (W + V) + aux_decl_566 y (W - V) = 2 * aux_decl_566 y W + 2 * aux_decl_566 y V := by
  have hn := aux_eq_lem_9091 W V
  have hd := norm_eq_of_complex_lem_35 (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [aux_decl_566, div_eq_mul_inv]
  linear_combination (aux_sym_1914 y * (aux_sym_1914 y ^ 2)⁻¹) * hn - (aux_sym_1914 y ^ 2)⁻¹ * hd

private lemma continuous_lem_72 (y : AuxStruct22 N) : Continuous fun V : AuxStruct22 N => aux_decl_566 y V := by
  unfold aux_decl_566 aux_sym_1914
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma eq_of_complex_lem_142 (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem complex_eq_lem_170 (y W U : AuxStruct22 N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => aux_decl_566 y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => aux_decl_566 y (W + t • U)) 0 s = aux_decl_566 y W + s ^ 2 * aux_decl_566 y U := by
  set f : ℂ → ℝ := fun t => aux_decl_566 y (W + t • U) with hf
  have hcont : Continuous f := (continuous_lem_72 y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * aux_decl_566 y W + 2 * s ^ 2 * aux_decl_566 y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have aux_sym_1270 : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = aux_decl_566 y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [aux_eq_lem_5340, eq_of_complex_lem_241, aux_sym_1270, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    eq_of_complex_lem_142 f s] at hsum
  linarith

theorem le_of_complex_lem_22 {y W U : AuxStruct22 N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (h_step_9445 : ∀ t ∈ sphere (0 : ℂ) |s|, aux_decl_566 y (W + t • U) - c t - ε * e t ≤ G + θ)
    (h_step_6437 : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (h_step_12173 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    aux_decl_566 y W + s ^ 2 * aux_decl_566 y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, h_step_7283⟩ := complex_eq_lem_170 y W U s
  have h_step_20276 : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => aux_decl_566 y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => aux_decl_566 y (W + t • U) - c t - ε * e t) 0 s := hfc.sub h_step_20276
  have hle := Real.circleAverage_mono_on_of_le_circle hg h_step_9445
  rw [Real.circleAverage_fun_sub hfc h_step_20276, Real.circleAverage_fun_sub hf hc, h_step_7283] at hle
  have aux_sym_4595 : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [aux_sym_4595] at hle
  have := mul_le_mul_of_nonneg_left h_step_12173 hε
  linarith

end aux_sym_5167.AuxNs5459.MeasureMatrixNs35
