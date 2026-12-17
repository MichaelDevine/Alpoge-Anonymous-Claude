module
public import Proofs.Measure.MeasureIntegralMatrix16
import Proofs.Measure.MeasureIntegrableIntegral59
import Proofs.Measure.MeasureIntegrableIntegralLe57

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4004
open aux_sym_10020

private theorem aux_sym_75 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem integral_eq_lem_88 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = integralDef_4 d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [integralDef_4, gaussianReal_map_neg]

theorem integral_eq_lem_117 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (integralDef_4 d ϑ + integralDef_4 d ϑ) = d ^ 2 := by
  have cut := AuxNs3710.integrable_lem_31 (aux_sym_75 d)
  have one : IntegrableOn (integralDef_4 d) (Ioi 0) := integrable_lem_54
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (aux_le_lem_3892 d) fun _ => le_rfl
  have key := AuxNs3710.integral_lem_18 (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (aux_sym_75 d) (by simp only [integral_eq_lem_88]; exact one.add one)
  have aux_sym_1112 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [integral_eq_lem_88, mul_pow, integral_const_mul, aux_sym_1112, mul_one] at key
  exact key.2.symm

variable {L : Type*} [aux_sym_7861 L]

theorem integral_eq_lem_110 (y : aux_sym_6440 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂aux_sym_6440.aux_decl_825 y 0 = ∫ a, max (a - ϑ) 0 ∂y.aux_decl_3 := by
  have e : aux_sym_6440.aux_decl_825 y 0 = y.aux_decl_3.map fun a => (a, 0) := aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), aux_sym_6440.aux_sym_8603]
    split_ifs with hb <;> simp [hb, ← aux_sym_6440.aux_eq_lem_3850, aux_sym_7861.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem eq_of_integral_lem {y : aux_sym_6440 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.aux_decl_3 = integralDef_4 d ϑ) :
    y.aux_decl_3 = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.aux_decl_3 := aux_sym_6440.aux_eq_lem_11641 y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (aux_sym_6440.integrable_lem_87 y y)
  refine AuxNs3710.eq_of_measure_integrable_lem int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (aux_sym_75 d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), integralDef_4]

theorem aux_eq_lem_8694 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = auxDef_3573 d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem aux_eq_zero_lem_2002 {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem eq_of_dist_nnreal_lem_3 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {x y : X} {ξ : ℝ≥0}
    (hn : aux_sym_2804 y = ξ * aux_sym_2804 x) (hd : dist y x = |(ξ : ℝ) - 1| * aux_sym_2804 x) : y = ξ • x := by
  have h := eq_of_nnreal_lem_359 ξ y x
  simp only [aux_sym_6129, aux_eq_lem_14871, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end aux_sym_4249.AuxNs4004
