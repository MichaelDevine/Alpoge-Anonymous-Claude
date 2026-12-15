module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart24
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpEqIntegrable

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs106

theorem integral_eq_lem_190 (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have var := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at var
  simpa using var

theorem measurable_eq_lem_44 (σ : ℝ) : gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg σ))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h

theorem convex_measure_eq_lem_80 : MemLp X 2 μ := by
  have := memLp_id_gaussianReal (μ := 0) (v := v) 2
  rw [← h] at this
  exact this.comp_of_map hX.aemeasurable

theorem integrable_exp_integral_eq_lem_2 : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← integral_eq_lem_190, ← h, integral_map hX.aemeasurable (by fun_prop)]

theorem integrable_exp_eq_lem_6 (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h] at this
  exact this.comp_measurable hX

theorem exp_integral_eq_lem_2 : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
  rw [← h, mgf_id_map hX.aemeasurable] at this
  simpa [mgf, integrable_exp_integral_eq_lem_2 hX h] using this

end One

theorem sum_integral_eq_lem_14 {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ) (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * c k * (X i ω * X k ω)) μ :=
    fun i k => ((h i).integrable_mul (h k)).const_mul _
  simp only [← integral_const_mul]
  simp only [← integral_finsetSum _ fun k _ => int _ k]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem convex_measure_eq_lem_6358 (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v) (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  obtain ⟨v₁, fst⟩ := h 1 0
  obtain ⟨v₂, snd⟩ := h 0 1
  simp only [NNReal.coe_one, NNReal.coe_zero, one_mul, zero_mul, add_zero, zero_add] at fst snd
  have all : ConvexMeasureNs1748 ν :=
    convex_measure_prop_of_integrable_exp_lem (integrable_exp_eq_lem_6 measurable_fst fst) (integrable_exp_eq_lem_6 measurable_snd snd)
  have m₁ := convex_measure_eq_lem_80 measurable_fst fst
  have m₂ := convex_measure_eq_lem_80 measurable_snd snd
  set Q : ℝ → ℝ → ℝ := fun s t => ∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν with hQ
  have form : ∀ s t, Q s t = s ^ 2 * v₁ + 2 * s * t * ∫ p, p.1 * p.2 ∂ν + t ^ 2 * v₂ := fun s t => by
    have i₁ := m₁.integrable_sq.const_mul (s ^ 2)
    have i₂ : Integrable (fun p : ℝ × ℝ => 2 * s * t * (p.1 * p.2)) ν := (m₁.integrable_mul m₂).const_mul _
    have i₁₂ : Integrable (fun p : ℝ × ℝ => s ^ 2 * p.1 ^ 2 + 2 * s * t * (p.1 * p.2)) ν := i₁.add i₂
    have i₃ := m₂.integrable_sq.const_mul (t ^ 2)
    rw [← integrable_exp_integral_eq_lem_2 measurable_fst fst, ← integrable_exp_integral_eq_lem_2 measurable_snd snd, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂, ← integral_add i₁₂ i₃]
    exact integral_congr_ae (.of_forall fun p => by ring)
  have polynomial_rings_prop_lem_62 : ∀ s > 0, ∀ t > 0, expIntegralDef_2 ν s t = Real.exp (Q s t / 2) := fun s hs t ht => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h ⟨s, hs.le⟩ ⟨t, ht.le⟩
    exact exp_integral_eq_lem_2 (by fun_prop) core_arithmetic_eq_lem_15176
  have core_arithmetic_eq_lem_14706 : ∀ s t, expIntegralDef_2 ν s t = Real.exp (Q s t / 2) := fun s t => by
    have sum_ne_zero_of_abs_lem : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually (lt_mem_nhds (by simp))
    have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℝ (fun τ => Real.exp (Q (1 + τ * (s - 1)) (1 + τ * (t - 1)) / 2)) Set.univ := by
      simp only [form]
      intro τ _
      fun_prop
    have eq := (all.analytic_eq_lem_30 (s - 1) (t - 1)).eq_of_eventuallyEq matrix_linear_eq_lem_6810 (z₀ := 0)
      (((sum_ne_zero_of_abs_lem (s - 1)).and (sum_ne_zero_of_abs_lem (t - 1))).mono fun τ hτ => polynomial_rings_prop_lem_62 _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  have line : ∀ (τ : ℝ) (p : ℝ × ℝ), τ * (s * p.1 + t * p.2) = τ * s * p.1 + τ * t * p.2 := fun τ p => by ring
  have nonneg : 0 ≤ Q s t := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(Q s t).toNNReal, ?_⟩
  rw [← Measure.map_id (μ := gaussianReal 0 _)]
  refine convex_measure_eq_of_integrable_measurable_lem (by fun_prop) measurable_id (fun τ => by simpa only [line] using all _ _) ?_
  funext τ
  rw [mgf_id_gaussianReal, mgf]
  simp only [line]
  refine (core_arithmetic_eq_lem_14706 _ _).trans (congrArg Real.exp ?_)
  rw [Real.coe_toNNReal _ nonneg, form, form]
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h

theorem sum_eq_lem_2034 (c : ι → ℝ) : ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let pair : Ω → ℝ × ℝ := fun ω => (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have measurable_exp_eq_of_cont_lem_2 : Measurable pair := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map pair).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    refine (h fun i => a * (c i).toNNReal + b * (-c i).toNNReal).imp fun v core_arithmetic_eq_lem_15176 => ?_
    rw [← core_arithmetic_eq_lem_15176, Measure.map_map (by fun_prop) measurable_exp_eq_of_cont_lem_2]
    congr 1
    funext ω
    simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, NNReal.coe_add, NNReal.coe_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (convex_measure_eq_lem_6358 (μ.map pair) cone 1 (-1)).imp fun v core_arithmetic_eq_lem_15176 => ?_
  rw [← core_arithmetic_eq_lem_15176, Measure.map_map (by fun_prop) measurable_exp_eq_of_cont_lem_2]
  congr 1
  funext ω
  simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, Real.coe_toNNReal']
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← max_zero_sub_max_neg_zero_eq_self (c i)]
  ring

theorem sum_integral_eq_lem_12 (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have sq : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := sum_eq_lem_2034 hX h (Pi.single i 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at core_arithmetic_eq_lem_15176
    exact convex_measure_eq_lem_80 (hX i) core_arithmetic_eq_lem_15176
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := sum_eq_lem_2034 hX h c
  rw [← sum_integral_eq_lem_14 sq, integrable_exp_integral_eq_lem_2 (by fun_prop) core_arithmetic_eq_lem_15176, Real.toNNReal_coe, core_arithmetic_eq_lem_15176]

end PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs106
