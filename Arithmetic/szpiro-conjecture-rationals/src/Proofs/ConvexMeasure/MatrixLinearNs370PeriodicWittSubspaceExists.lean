module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure150

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section Periodic
variable {w c : ℝ → ℝ} (hw : Continuous w) (hper : Function.Periodic w 1) (hc : Measurable c)
  (m m' : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure m']
include hw hper

private theorem witt_subspace_exists_lem_6 : ∃ C, ∀ x, ‖w x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hper.isBounded_of_continuous one_ne_zero hw)
  exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩

include hc
private theorem cont_abs_eq_zero_lem_2 : Continuous fun u => ∫ μ, w (c μ - u) ∂m := by
  obtain ⟨C, hC⟩ := witt_subspace_exists_lem_6 hw hper
  refine continuous_of_dominated (bound := fun _ => C) (fun u => ?_) (fun u => ae_of_all _ fun μ => hC _)
    (integrable_const C) (ae_of_all _ fun μ => by fun_prop)
  exact (hw.measurable.comp (hc.sub_const u)).aestronglyMeasurable

private theorem integral_eq_lem_200 (a : ℝ) :
    ∫ u in a..a + 1, ∫ μ, w (c μ - u) ∂m = m.real Set.univ * ∫ t in (0 : ℝ)..0 + 1, w t := by
  obtain ⟨C, hC⟩ := witt_subspace_exists_lem_6 hw hper
  have inner : ∀ μ, ∫ u in a..a + 1, w (c μ - u) = ∫ t in (0 : ℝ)..0 + 1, w t := fun μ => by
    rw [intervalIntegral.integral_comp_sub_left, ← hper.intervalIntegral_add_eq (c μ - (a + 1))]
    congr 1
    ring
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a (a + 1))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [intervalIntegral_integral_swap]
  · simp only [inner, integral_const, smul_eq_mul]
  · refine Integrable.of_bound ?_ C (ae_of_all _ fun q => hC _)
    exact (hw.measurable.comp ((hc.comp measurable_snd).sub measurable_fst)).aestronglyMeasurable

private theorem integral_eq_lem_70 (hm : m Set.univ = m' Set.univ)
    (h : ∀ u, ∫ μ, w (c μ - u) ∂m ≤ ∫ μ, w (c μ - u) ∂m') (u : ℝ) :
    ∫ μ, w (c μ - u) ∂m = ∫ μ, w (c μ - u) ∂m' := by
  by_contra coeff_ne_zero_of_val_lem
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (lt_add_one u)
    (cont_abs_eq_zero_lem_2 hw hper hc m).continuousOn (cont_abs_eq_zero_lem_2 hw hper hc m').continuousOn (fun x _ => h x)
    ⟨u, ⟨le_rfl, (lt_add_one u).le⟩, (h u).lt_of_ne coeff_ne_zero_of_val_lem⟩
  rw [integral_eq_lem_200 hw hper hc, integral_eq_lem_200 hw hper hc, Measure.real, Measure.real, hm] at lt
  exact lt_irrefl _ lt
end Periodic

variable {p : ℕ} [Fact p.Prime]
private def mvpoly_poly_sum_eq_zero_lem_14 (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2

private theorem cont_lt_lem_8 : Continuous (mvpoly_poly_sum_eq_zero_lem_14 p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ContinuousOn.comp_fract'' (f := fun t : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ t) ^ 2)
    (Continuous.continuousOn ?_) ?_
  · have := Real.continuous_const_rpow hp.ne'
    fun_prop
  · simp only [Real.rpow_zero, Real.rpow_one]
    ring

omit [Fact p.Prime] in
private theorem log_lt_lem_34 : Function.Periodic (mvpoly_poly_sum_eq_zero_lem_14 p) 1 := fun t => by
  rw [mvpoly_poly_sum_eq_zero_lem_14, mvpoly_poly_sum_eq_zero_lem_14, Int.fract_add_one]

private theorem polynomial_rings_eq_lem_6998 {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ) :
    2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 =
      l ^ 2 * mvpoly_poly_sum_eq_zero_lem_14 p (Real.logb p μ - Real.logb p l) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have fr : Int.fract (Real.logb p μ - Real.logb p l) =
      Real.logb p μ - Real.logb p l + (⌈Real.logb p (l / μ)⌉ : ℤ) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ.ne', ← neg_sub (Real.logb p l), Int.floor_neg]
    push_cast
    ring
  rw [mvpoly_poly_sum_eq_zero_lem_14, fr, Real.rpow_add hp₀, Real.rpow_sub hp₀, Real.rpow_logb hp₀ hp.ne' hμ, Real.rpow_logb hp₀ hp.ne' hl,
    Real.rpow_intCast]
  field_simp

private theorem log_integral_eq_lem_14 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ} (hl : 0 < l) :
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * ∫ μ, mvpoly_poly_sum_eq_zero_lem_14 p (Real.logb p μ - Real.logb p l) ∂m := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 h] with μ hμ using polynomial_rings_eq_lem_6998 hl (zero_lt_one.trans_le hμ.1)

theorem convex_measure_eq_of_log_integral_lem {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0) (hm : m Set.univ = m' Set.univ)
    (le : ∀ l : ℝ≥0, 0 < l → ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have diff_on_diff_exists_lem_8 : Measurable (Real.logb p) := Real.measurable_log.div_const _
  have key := integral_eq_lem_70 (cont_lt_lem_8 (p := p)) log_lt_lem_34 diff_on_diff_exists_lem_8 m m' hm fun u => by
    have pos : 0 < (p : ℝ) ^ u := Real.rpow_pos_of_pos hp₀ u
    have := le (NNReal.mk _ pos.le) pos
    rw [NNReal.coe_mk, log_integral_eq_lem_14 h pos, log_integral_eq_lem_14 h' pos, Real.logb_rpow hp₀ hp.ne'] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine convex_measure_prop_lem_150 h h' fun l hl => ?_
  have hl' : (0 : ℝ) < l := hl
  simp only [ConvexMeasureNs884.integralDef_32, ConvexMeasureNs884.const, ConvexMeasureNs884.logPrimeDef_8, hl'.ne', ite_false]
  rw [log_integral_eq_lem_14 h hl', log_integral_eq_lem_14 h' hl', key]

end PlacedTensorLiouville.MatrixLinearNs370
