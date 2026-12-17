module

public import Proofs.Measure.MeasureIntegralMatrix10
import Proofs.Measure.MeasureIntegrableIntegral4
import Proofs.Measure.MeasureIntegrableIntegralLe12

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4004
open aux_sym_10020

private theorem aux_sym_75 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integral_eq_lem_88 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = integralDef_4 d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [integralDef_4, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem integral_eq_lem_117 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (integralDef_4 d ϑ + integralDef_4 d ϑ) = d ^ 2 := by
  have anti : Antitone (integralDef_4 d) := fun ϑ h_step_43419 h =>
    integral_mono (AuxNs3710.integrable_lem_31 (aux_sym_75 d) _) (AuxNs3710.integrable_lem_31 (aux_sym_75 d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrable_lem_54 anti (aux_le_lem_3892 d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (AuxNs3710.integral_lem_18 (by fun_prop) (aux_sym_75 d)
    (by simp only [integral_eq_lem_88]; exact int.add int)).2
  simp only [integral_eq_lem_88, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [aux_sym_7861 L]

theorem integral_eq_lem_110 (y : aux_sym_6440 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂aux_sym_6440.aux_decl_825 y 0 = ∫ a, max (a - ϑ) 0 ∂y.aux_decl_3 := by
  have e := aux_sym_6440.eq_of_nnreal_lem_490 1 0 y y
  rw [aux_sym_6440.aux_eq_lem_15952, aux_sym_6440.aux_eq_lem_4879, ← aux_sym_6440.aux_eq_lem_274] at e
  rw [e, aux_sym_6440.aux_decl_3, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem eq_of_integral_lem {y : aux_sym_6440 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.aux_decl_3 = integralDef_4 d ϑ) :
    y.aux_decl_3 = (gaussianReal 0 1).map fun z => d * z := by
  refine AuxNs3710.eq_of_measure_integrable_lem ((aux_sym_6440.aux_lem_10232 y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (aux_sym_75 d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), integralDef_4]

theorem aux_eq_lem_8694 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = auxDef_3573 d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem aux_eq_zero_lem_2002 {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem eq_of_dist_nnreal_lem_3 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {x y : X} {ξ : ℝ≥0}
    (hn : aux_sym_2804 y = ξ * aux_sym_2804 x) (hd : dist y x = |(ξ : ℝ) - 1| * aux_sym_2804 x) : y = ξ • x := by
  have prod := dist_lem y x
  have sq := dist_lem y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [eq_of_nnreal_lem_359, aux_eq_lem_14871, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end aux_sym_4249.AuxNs4004
