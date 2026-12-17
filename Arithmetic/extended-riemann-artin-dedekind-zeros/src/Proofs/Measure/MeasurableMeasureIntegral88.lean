module

public import Proofs.Measure.MeasureIntegralMatrix16
public import Proofs.Measure.MeasurableMeasureIntegrable61

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs640

theorem continuous_lem_63 {d : ℝ} (hd : d ≠ 0) (b : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => auxDef_3573 p.1 p.2) (d, b) := by
  have ms (p : ℝ × ℝ) : MeasurableSet {z : ℝ | p.2 ≤ p.1 * z} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine (continuousAt_of_dominated (bound := 1) (.of_forall fun p =>
    (measurable_one.indicator (ms p)).aestronglyMeasurable)
    (.of_forall fun p => .of_forall fun z => (norm_indicator_le_norm_self _ _).trans (by simp))
    (integrable_const 1) ?_).congr (.of_forall fun p => integral_indicator_one (ms p))
  filter_upwards [Measure.ae_ne _ (b / d)] with z hz
  rcases (show d * z ≠ b by rintro rfl; simp [hd] at hz).lt_or_gt with h | h
  · exact EventuallyEq.continuousAt (y := 0) (by
      filter_upwards [(continuousAt_fst.mul continuousAt_const).eventually_lt continuousAt_snd h]
        with p hp using Set.indicator_of_notMem (not_le.2 hp) 1)
  · exact EventuallyEq.continuousAt (y := 1) (by
      filter_upwards [continuousAt_snd.eventually_lt (continuousAt_fst.mul continuousAt_const) h]
        with p hp using Set.indicator_of_mem hp.le 1)
theorem aux_eq_lem_11467 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) : measureProdDef p q r = measureProdDef p' q' r' :=
  eq_of_measure_lem_9 (aux_lem_24075 _ _ _) (aux_lem_24075 _ _ _) fun s _ t _ => by
    rw [exp_eq_lem_104, exp_eq_lem_104]
    congr 1
    linear_combination (s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃) / 2
theorem aux_eq_lem_8572 {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : B ^ 2 ≤ A * C) :
    √A ^ 2 = A ∧ √A * (B / √A) = B ∧ (B / √A) ^ 2 + √(C - (B / √A) ^ 2) ^ 2 = C := by
  rcases hA.eq_or_lt with rfl | pos
  · obtain rfl : B = 0 := by nlinarith
    simp [Real.sq_sqrt hC]
  have e : B ^ 2 / A ≤ C := by rwa [div_le_iff₀ pos, mul_comm]
  have := (Real.sqrt_pos.2 pos).ne'
  refine ⟨Real.sq_sqrt hA, by field_simp, ?_⟩
  rw [div_pow, Real.sq_sqrt hA, Real.sq_sqrt (sub_nonneg.2 e)]
  ring
theorem integral_tendsto_of_continuous_lem_3 {p q r : ℕ → ℝ} {p' q' r' : ℝ} (hp : Tendsto p atTop (𝓝 p'))
    (hq : Tendsto q atTop (𝓝 q')) (hr : Tendsto r atTop (𝓝 r')) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (bound : ∀ z, |f z| ≤ 1) :
    Tendsto (fun k => ∫ z, f z ∂measureProdDef (p k) (q k) (r k)) atTop
      (𝓝 (∫ z, f z ∂measureProdDef p' q' r')) := by
  simp only [integral_prod_of_continuous_lem _ _ _ hf]
  exact tendsto_integral_of_dominated_convergence 1
    (fun k => (hf.comp (by fun_prop)).aestronglyMeasurable) (integrable_const 1)
    (fun k => .of_forall fun z => bound _) (.of_forall fun z => (hf.tendsto _).comp
      ((hp.mul_const _).prodMk_nhds ((hq.mul_const _).add (hr.mul_const _))))
end aux_sym_4249.AuxNs640
