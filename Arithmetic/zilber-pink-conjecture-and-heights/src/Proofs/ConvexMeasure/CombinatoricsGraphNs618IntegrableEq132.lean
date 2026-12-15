module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Data2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.ConvexMeasureNs1912

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : Data2 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem integrable_eq_lem_132 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.MatrixLinearNs2022.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.val_fld_5168
  set K : ℝ := (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.MatrixLinearNs2022.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.MatrixLinearNs2022.convex_measure_eq_lem_2594 i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have h_mem_hyp_1844 : (D.MatrixLinearNs2022.b i m μ : ℝ) = K * D.MatrixLinearNs2022.a i m μ := by simp [ArtinGaloisNs2146.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, h_mem_hyp_1844]
    have polynomial_rings_lt_lem_106 : (D.MatrixLinearNs2022.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.MatrixLinearNs2022.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.MatrixLinearNs2022.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.MatrixLinearNs2022.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul polynomial_rings_lt_lem_106 hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.MatrixLinearNs2022.a i m μ = 0 := g.convex_measure_eq_zero_of_exp_lem (D.MatrixLinearNs2022.prop_fld_2110 i) m hμ
    rw [h_mem_hyp_1844, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem convex_measure_eq_lem_6450 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b i) = D.MatrixLinearNs2022.MatrixLinearNs298 * IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a i) := by
  have h_le_hyp_13260 : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := le_trans g.val_fld_5168.le D.MatrixLinearNs2022.prop_fld_398
  unfold IsPrimeSumIntegralNeZeroPred
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [ArtinGaloisNs2146.b, NNReal.coe_mul, Real.coe_toNNReal _ h_le_hyp_13260]
  ring

theorem sum_mem_lem_2066 (A : Finset (σ₀ ⊕ Unit)) :
    D.MatrixLinearNs2022.polynomialRingsDef_1168 D.lo A = D.lo * ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.coreArithmeticDef_804 m μ fun h' => h ?_).1
    simp only [ArtinGaloisNs2146.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have h_eq_hyp_4572 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ) * min D.lo μ / μ) =
      D.lo * (IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ)) - IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ))) := by
    unfold IsPrimeSumIntegralNeZeroPred
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (integrable_eq_lem_132 D _ m) (integrable_eq_lem_132 D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.MatrixLinearNs2022.τ → D.MatrixLinearNs2022.b (none, τ') = D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ') := fun τ' h => by
    funext m μ
    show D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal * D.MatrixLinearNs2022.a (none, τ') m μ = D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal * D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), τ') m μ
    rw [D.MatrixLinearNs2022.eq τ' h]
  have h_sum_hyp_246 : ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (none, τ')) = IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.MatrixLinearNs2022.τ, IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (none, τ')))
      (Finset.mem_univ D.MatrixLinearNs2022.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have h_sum_hyp_238 : ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) =
      IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.MatrixLinearNs2022.τ, IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')))
      (Finset.mem_univ D.MatrixLinearNs2022.τ)).symm
  unfold ArtinGaloisNs2146.polynomialRingsDef_1168
  rw [h_eq_hyp_4572]
  linear_combination D.lo * h_sum_hyp_238 - D.lo * h_sum_hyp_246

theorem convex_measure_eq_lem_7406 : D.MatrixLinearNs2022.polynomialRingsDef_1168 D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.MatrixLinearNs2022.MatrixLinearNs298 * D.mvpolyPolyProdDef_8 := by
  rw [sum_mem_lem_2066, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, convex_measure_eq_lem_6450, ← Finset.mul_sum]
  unfold Data2.mvpolyPolyProdDef_8 Data2.sumDef_244
  ring

theorem convex_measure_eq_lem_5456 : D.MatrixLinearNs2022.polynomialRingsDef_1168 D.lo ∅ = D.lo * D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_244 := by
  rw [sum_mem_lem_2066]
  simp only [Finset.sum_empty, mul_zero, add_zero, convex_measure_eq_lem_6450, ← Finset.mul_sum]
  unfold Data2.sumDef_244
  ring

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.ConvexMeasureNs1912
