module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.MatrixLinear.FieldMatrixLinearInj
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs248
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs924

theorem integrable_eq_lem_132 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
    {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (MatrixLinearNs2022.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.val_fld_5168
  set C : ℝ := (MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ) with hC
  have val_fld_5594 : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (MatrixLinearNs2022.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((MatrixLinearNs2022.convex_measure_eq_lem_2594 i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have h_mem_hyp_1844 : (MatrixLinearNs2022.b i m μ : ℝ) = C * MatrixLinearNs2022.a i m μ := by simp [ArtinGaloisNs2146.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, h_mem_hyp_1844]
    have polynomial_rings_lt_lem_106 : (MatrixLinearNs2022.a i m μ : ℝ) ≤ 1 := by exact_mod_cast MatrixLinearNs2022.le_one i m μ
    have ha0 : (0 : ℝ) ≤ MatrixLinearNs2022.a i m μ := NNReal.coe_nonneg _
    have h1 : (MatrixLinearNs2022.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul polynomial_rings_lt_lem_106 hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 val_fld_5594]
  · have h0 : MatrixLinearNs2022.a i m μ = 0 := g.convex_measure_eq_zero_of_exp_lem (MatrixLinearNs2022.prop_fld_2110 i) m hμ
    rw [h_mem_hyp_1844, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg val_fld_5594 hβ.le) _

end ConvexMeasureNs924

theorem convex_measure_prop_lem_352 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
    {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)
    (h_measurable_hyp_14 : 0 < MatrixLinearNs2022.MatrixLinearNs298) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_le_hyp_860 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi) :
    hi * sumDef_352 sc.n MatrixLinearNs2022.b ≤
      MatrixLinearNs2022.polynomialRingsDef_1168 hi ((Finset.univ.erase MatrixLinearNs2022.j).map Function.Embedding.inr) - MatrixLinearNs2022.D₁ +
        hi / lo * MatrixLinearNs2022.polynomialRingsDef_1168 lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have h_step_hyp_29220 : ∀ i m μ, (MatrixLinearNs2022.b i m μ : ℝ) = (MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ) * MatrixLinearNs2022.a i m μ := fun i m μ => by
    simp [ArtinGaloisNs2146.b]
  have hd : ∀ m μ, ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine h_le_hyp_860 m μ fun h' => h ?_
    rw [h_step_hyp_29220, h_step_hyp_29220, ← mul_sub, h', mul_zero]
  have hint := fun i m => ConvexMeasureNs924.integrable_eq_lem_132 MatrixLinearNs2022 i m
  have h_sum_mem_hyp_54 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) * min hi μ / μ) = MatrixLinearNs2022.D₁ := by
    unfold ArtinGaloisNs2146.D₁ sumIntegralDef_2
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have h_sum_mem_hyp_4 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) * min lo μ / μ) =
      lo * (IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) - IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ))) := by
    unfold IsPrimeSumIntegralNeZeroPred
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have h_step_hyp_54808 : MatrixLinearNs2022.polynomialRingsDef_1168 hi ((Finset.univ.erase MatrixLinearNs2022.j).map Function.Embedding.inr) - MatrixLinearNs2022.D₁ =
      hi * ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase MatrixLinearNs2022.j, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr b'), τ')) := by
    unfold ArtinGaloisNs2146.polynomialRingsDef_1168
    rw [h_sum_mem_hyp_54, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have h_step_hyp_52654 : hi / lo * MatrixLinearNs2022.polynomialRingsDef_1168 lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) +
        hi * (IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) - IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ))) +
        hi * ∑ a', ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inl a'), τ')) := by
    unfold ArtinGaloisNs2146.polynomialRingsDef_1168
    rw [h_sum_mem_hyp_4, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) +
        (IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) - IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ))) +
        ∑ a', ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr b'), τ')) =
      ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) +
        ∑ b' ∈ Finset.univ.erase MatrixLinearNs2022.j, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr b'), τ')))
      (Finset.mem_univ MatrixLinearNs2022.j)).symm
  have h_sum_hyp_258 : sumDef_352 sc.n MatrixLinearNs2022.b =
      ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, τ')) + ∑ a', ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inl a'), τ')) +
        (∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) +
          ∑ b' ∈ Finset.univ.erase MatrixLinearNs2022.j, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr b'), τ'))) := by
    unfold sumDef_352
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have h_sum_hyp_246 : ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, τ')) = IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) +
      ∑ τ' ∈ Finset.univ.erase MatrixLinearNs2022.τ, IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (none, τ')))
      (Finset.mem_univ MatrixLinearNs2022.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := MatrixLinearNs2022.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : MatrixLinearNs2022.b (none, τ') = MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ') := by
      funext m μ
      show MatrixLinearNs2022.MatrixLinearNs298.toNNReal * MatrixLinearNs2022.a (none, τ') m μ = MatrixLinearNs2022.MatrixLinearNs298.toNNReal * MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), τ') m μ
      rw [h]
    exact congrArg (IsPrimeSumIntegralNeZeroPred sc.n) hb
  have h_sum_hyp_238 : ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) =
      IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) +
        ∑ τ' ∈ Finset.univ.erase MatrixLinearNs2022.τ, IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')))
      (Finset.mem_univ MatrixLinearNs2022.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * h_sum_hyp_258 - h_step_hyp_54808 - h_step_hyp_52654 + hi * h_sum_hyp_246 - hi * h_sum_hyp_238

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs248
