module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs500

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

theorem integrable_eq_of_measurable_lem_36 {g : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ht : g.CoreArithmeticNs2604 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.val_fld_5168
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have h_eq_hyp_8490 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.convex_measure_eq_zero_of_exp_lem ht m hI]
    simp

theorem convex_measure_eq_lem_386 (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    IsPrimeSumIntegralNeZeroPred n (fun m μ => A.toNNReal * a m μ) = A * IsPrimeSumIntegralNeZeroPred n a := by
  unfold IsPrimeSumIntegralNeZeroPred
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : CoreArithmeticNs226 L} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem convex_measure_eq_lem_5456 (t : ℝ) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ D.lo) : D.MatrixLinearNs2022.polynomialRingsDef_1168 t ∅ = t * D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_244 := by
  have h_measurable_hyp_14 : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := le_trans g.val_fld_5168.le D.MatrixLinearNs2022.prop_fld_398
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.MatrixLinearNs2022.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrable_eq_of_measurable_lem_36 (D.MatrixLinearNs2022.prop_fld_2110 i) (D.MatrixLinearNs2022.le_one i) (D.MatrixLinearNs2022.convex_measure_eq_lem_2594 i).1 m
  have h_eq_hyp_4572 : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ) * min t μ / μ) =
      t * D.MatrixLinearNs2022.MatrixLinearNs298 * ((∫ μ in Set.Ioi (0 : ℝ), (D.MatrixLinearNs2022.a (none, D.MatrixLinearNs2022.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [ArtinGaloisNs2146.b, NNReal.coe_mul, Real.coe_toNNReal _ h_measurable_hyp_14]
    by_cases hd : (D.MatrixLinearNs2022.a (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.coreArithmeticDef_804 m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ) * min t μ / μ) =
      t * D.MatrixLinearNs2022.MatrixLinearNs298 * (IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (none, D.MatrixLinearNs2022.τ)) -
        IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => h_eq_hyp_4572 m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), τ')) - IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (none, τ'))) =
      IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ)) - IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a (none, D.MatrixLinearNs2022.τ)) :=
    Finset.sum_eq_single D.MatrixLinearNs2022.τ (fun τ' _ h => by simp [D.MatrixLinearNs2022.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have h_sum_hyp_258 : ∀ i, IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b i) = D.MatrixLinearNs2022.MatrixLinearNs298 * IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a i) := fun i =>
    convex_measure_eq_lem_386 sc.n h_measurable_hyp_14 (D.MatrixLinearNs2022.a i)
  unfold ArtinGaloisNs2146.polynomialRingsDef_1168 ArtinGaloisNs750.sumDef_244
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [h_sum_hyp_258]
  rw [← Finset.mul_sum]
  linear_combination t * D.MatrixLinearNs2022.MatrixLinearNs298 * hdiff

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs500
