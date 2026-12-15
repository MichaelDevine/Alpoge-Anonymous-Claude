module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2218
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart38

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem convex_measure_prop_of_measurable_card_lem_42 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((zmodDef_358 S n N' U A C E₁ E₂).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) (zmodDef_164 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * matrixMatrixDef_4 p n (A - C) (A - C)) + δ := by
  obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
  have h_le_hyp_4022 : 0 ≤ (zmodDef_38 p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2) * (zmodDef_38 p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2) * (zmodDef_38 p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' prop_fld_1140 h_le_hyp_11244 ι _ U hU s
  have h_le_hyp_926 : δ' ≤ 1 := h_le_hyp_11244.trans (min_le_left _ _)
  have h_le_hyp_4360 := (le_div_iff₀ hD).1 (h_le_hyp_11244.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  obtain ⟨h_step_hyp_16730, prop_fld_1338, hUc, -, h_step_hyp_39804⟩ := hU
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC h_step_hyp_16730 prop_fld_1338 hpos hUc hAC
  have h_step_hyp_26934 := (zmod_prop_of_measurable_disjoint_lem S hW hN' hE h_step_hyp_16730 prop_fld_1338 hUI (matrixLinearDef_1294 n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := convex_measure_eq_of_disjoint_lem_50 (n := n) prop_fld_1338 hpos hUc hAC
  have e1 : (fun m μ => IsMeasurableCardSumEqZeroPred n U (matrixLinearDef_1294 n U A C) (IsSumLtPred20 n U A C) m μ + sumDef_426 U (matrixLinearDef_1294 n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => IsMeasurableCardSumEqZeroPred n U (matrixLinearDef_1294 n U A C) (IsSumLtPred20 n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold zmodDef_358
  rw [h_step_hyp_26934, e1, e2]
  have htm : ∀ m, Measurable (sumDef_426 U (matrixLinearDef_1294 n U A C) m) := measurable_prop_lem_38 h_step_hyp_16730 _
  have h_norm_le_hyp_118 : ∀ m μ, sumDef_426 U (matrixLinearDef_1294 n U A C) m μ ≤ A m μ - C m μ := convex_measure_le_of_disjoint_lem_4 prop_fld_1338 hpos
  have h_step_hyp_49988 : ∀ m μ, μ ∉ matrix_linear_eq_lem_80 p → sumDef_426 U (matrixLinearDef_1294 n U A C) m μ = 0 :=
    fun m μ hμ => prime_disjoint_eq_zero_lem _ m fun i hi => hμ (hUI i hi)
  have core_arithmetic_eq_lem_4152 : ∀ m, n ≤ m → sumDef_426 U (matrixLinearDef_1294 n U A C) m = 0 := fun m hm => by
    funext μ
    simp [sumDef_426, hγ m hm]
  have hA' := ConvexMeasureNs2072.convex_measure_eq_of_measurable_lem_94 hA hC hAC htm h_norm_le_hyp_118 h_step_hyp_49988 core_arithmetic_eq_lem_4152 (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := ConvexMeasureNs2072.convex_measure_eq_of_measurable_lem_94 hA hC hAC htm h_norm_le_hyp_118 h_step_hyp_49988 core_arithmetic_eq_lem_4152 hu1
  have hd := convex_measure_eq_of_zmod_lem_358 S hA' hC' hA hC hE s
  have mvpoly_poly_le_lem_86 : ∀ {a : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n a → ∀ i, ConvexMeasureNs444.ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ : ℝ)) :=
    fun ha i => ConvexMeasureNs444.convex_measure_eq_of_measurable_lem_62 (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have h_step_hyp_18312 : ∀ i, ConvexMeasureNs444.ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i) μ : ℝ)) :=
    fun i => ConvexMeasureNs444.convex_measure_eq_of_measurable_lem_62 ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have matrix_linear_exists_lem_288 : ∀ i < n, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) i))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i)) +
      primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) i))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2) * (zmodDef_38 p).real Set.univ := by
    intro i hi
    have mvpoly_poly_eq_lem_1986 := ConvexMeasureNs2072.convex_measure_eq_lem_1988 ((mvpoly_poly_le_lem_86 hA' i).core_arithmetic_prop_lem_12 (mvpoly_poly_le_lem_86 hA i))
    have polynomial_rings_eq_lem_4406 := ConvexMeasureNs2072.convex_measure_eq_lem_1988 ((mvpoly_poly_le_lem_86 hC' i).core_arithmetic_prop_lem_12 (mvpoly_poly_le_lem_86 hC i))
    have polynomial_rings_eq_lem_3516 := ((h_step_hyp_18312 i).mul (h_step_hyp_18312 i)).sum_mem_lem_8 (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have polynomial_rings_exists_lem_690 : ConvexMeasureNs444.ConvexMeasureNs2218 (fun _ : ℝ => δ' * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [primeIntegralPrimeDef_4, primeIntegralPrimeDef]
    rw [ConvexMeasureNs444.core_arithmetic_le_lem_6626 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2)) ∂zmodDef_38 p := by
          refine integral_mono (mvpoly_poly_eq_lem_1986.add polynomial_rings_eq_lem_4406).integrable_supp_eq_lem (polynomial_rings_eq_lem_3516.add polynomial_rings_exists_lem_690).integrable_supp_eq_lem fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
          · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (convex_measure_le_lem_700 hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (matrixLinearDef_1294 n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold matrixLinearDef_1294
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have h_eq_hyp_6816 := hUI j hx
                have hx0 := hpos j x hx
                have ho := h_step_hyp_39804 (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [zmodDef_194, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem h_eq_hyp_6816] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x h_eq_hyp_6816).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have h_le_hyp_260 : ((A i μ : ℝ) - C i μ) - (matrixLinearDef_1294 n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (sumDef_426 U (matrixLinearDef_1294 n U A C) i μ : ℝ) = (matrixLinearDef_1294 n U A C i j : ℝ) * μ := by
              rw [convex_measure_eq_of_disjoint_lem_76 prop_fld_1338 _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have h_le_hyp_634 : (sumDef_426 U (matrixLinearDef_1294 n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (h_norm_le_hyp_118 i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := ConvexMeasureNs2072.convex_measure_le_lem_2358 (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (sumDef_426 U (matrixLinearDef_1294 n U A C) i μ : ℝ)) (μ := μ) (B := core_arithmetic_mem_lem_582) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) h_le_hyp_634 (by rw [ht]; exact h_le_hyp_260) prop_fld_1140.le h_le_hyp_926 hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((sumDef_426 U (matrixLinearDef_1294 n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add polynomial_rings_eq_lem_3516.integrable_supp_eq_lem polynomial_rings_exists_lem_690.integrable_supp_eq_lem, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ matrixMatrixDef_4 p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (zmodDef_164 S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) E₁ E₂ s)
      (zmodDef_164 S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * matrixMatrixDef_4 p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold finrankSubmoduleLogDef matrixMatrixDef_4
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2) * (zmodDef_38 p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => matrix_linear_exists_lem_288 i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2) * (zmodDef_38 p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * core_arithmetic_mem_lem_582 + (p : ℝ) ^ 2) * (zmodDef_38 p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * matrixMatrixDef_4 p n (A - C) (A - C))
  have core_arithmetic_exists_lem_758 : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have h_step_hyp_61424 : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * matrixMatrixDef_4 p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg h_step_hyp_61424 two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * matrixMatrixDef_4 p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * matrixMatrixDef_4 p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * matrixMatrixDef_4 p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg core_arithmetic_exists_lem_758 (Real.sqrt_nonneg (2 * matrixMatrixDef_4 p n (A - C) (A - C)))) hδ.le]

theorem convex_measure_prop_of_measurable_card_lem_38 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U →
      ∀ B : WittSubspaceNs122, -mass_2 p n A - mass_2 p n C - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) (zmodDef_358 S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' prop_fld_1140 _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have val_fld_5684 : ∀ (a c : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → ∀ w : OnePoint (ZMod p),
      -(mass_2 p n a + mass_2 p n c) ≤ tensorLiouvilleDef_126 (zmodDef_164 S n a c E₁ E₂ w) (B.mvpoly_poly_eq_lem_14 W) := by
    intro a c ha hc w
    rw [AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_68]
    have := sum_le_lem_228 S (AnalyticZeroFree.Cone.CoreArithmeticNs2430.zmod_eq_lem_640 ha hc) (AnalyticZeroFree.Cone.CoreArithmeticNs2430.zmod_eq_lem_570 hE w) B
    simpa [Fin.sum_univ_two] using this
  have h_step_hyp_22144 : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, artinGaloisDef_1432 V μ ≤ b) → ∀ m, m < n →
      -(mass_2 p n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 V)) + mass_2 p n (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 V))) ≤
        tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) (zmodDef_20 S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (artinGaloisDef_1432 V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 V)) := ConvexMeasureNs2072.convex_measure_prop_of_measurable_lem_60 (by omega) hgm hb
    have hc : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 V)) := ConvexMeasureNs2072.convex_measure_prop_of_measurable_lem_60 (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold zmodDef_20
    rw [convex_measure_eq_lem_5064]
    have hg := sum_le_of_zmod_lem_36 N' (fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 V)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 V)) E₁ E₂ v) (B.mvpoly_poly_eq_lem_14 W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => val_fld_5684 _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold zmodDef_358 zmodDef_332
  set γ := matrixLinearDef_1294 n U A C with h_step_hyp_14522
  set φ := IsSumLtPred20 n U A C with h_step_hyp_7710
  choose lo h_le_hyp_15048 h_log_le_hyp_304 using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, artinGaloisDef_1432 (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_log_le_hyp_304 i hμ).2
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  have h_sum_hyp_258 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (mass_2 p n (IsPrimeZmodLtPred4 (q.1 + 1) (artinGaloisDef_1432 (U q.2))) + mass_2 p n (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)))) +
      (mass_2 p n φ + mass_2 p n φ) ≤ mass_2 p n A + mass_2 p n C := by
    have h_step_hyp_46704 : ∀ i, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 (U i)) = artinGaloisDef_1432 (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h2, artinGaloisDef_1432, Set.indicator_of_notMem hμ]
    have h_step_hyp_51620 : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have h_step_hyp_9232 : ∀ i, ConvexMeasureNs1140 p (artinGaloisDef_1432 (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
    have h_le_hyp_3706 : ∀ m μ, sumDef_426 U γ m μ ≤ A m μ := fun m μ =>
      (convex_measure_le_of_disjoint_lem_4 (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have h_step_hyp_4884 : ∀ m, ConvexMeasureNs1140 p (sumDef_426 U γ m) := fun m =>
      ⟨measurable_prop_lem_38 hU.1 γ m, ⟨core_arithmetic_mem_lem_582, by rintro _ ⟨x, -, rfl⟩; exact (h_le_hyp_3706 m x).trans (hBA m x)⟩⟩
    have PolynomialRingsNs1186 : ∀ i k, k ≤ n → mass_2 p n (IsPrimeZmodLtPred4 k (artinGaloisDef_1432 (U i))) = k * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) := by
      intro i k hk
      unfold mass_2
      rw [← h_step_hyp_51620 k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold IsPrimeZmodLtPred4
      split_ifs
      · rw [h_step_hyp_46704 i]
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, primeIntegralPrimeDef_2]
    have PolynomialRingsNs2176 : ∀ m, primeIntegralPrimeDef_2 p (sumDef_426 U γ m) = ∑ i, (γ m i : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) := by
      intro m
      unfold primeIntegralPrimeDef_2 sumDef_426
      push_cast
      rw [integral_finsetSum _ fun i _ => (matrix_linear_exists_lem_1090 (h_step_hyp_9232 i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have MatrixLinearNs1124 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (mass_2 p n (IsPrimeZmodLtPred4 (q.1 + 1) (artinGaloisDef_1432 (U q.2))) + mass_2 p n (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [PolynomialRingsNs2176, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PolynomialRingsNs1186 i (m + 1) (by omega), PolynomialRingsNs1186 i m (by omega)]
      push_cast
      ring
    have MatrixLinearNs1284 : ∀ j, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j)) = primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
      intro j
      have matrix_linear_exists_lem_288 : ∀ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j) μ : ℝ) =
          AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (sumDef_426 U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
        · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
          rw [← convex_measure_eq_of_disjoint_lem_50 (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [IsMeasurableCardSumEqZeroPred, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, prime_disjoint_eq_zero_lem _ _ hμ']
      unfold primeIntegralPrimeDef_2
      simp_rw [matrix_linear_exists_lem_288]
      rw [integral_add (matrix_linear_exists_lem_1090 (ConvexMeasureNs2072.convex_measure_eq_lem_7328 hφ j))
          (integrable_finsetSum _ fun m _ => matrix_linear_exists_lem_1090 (h_step_hyp_4884 m)),
        integral_finsetSum _ fun m _ => matrix_linear_exists_lem_1090 (h_step_hyp_4884 m)]
    have PolynomialRingsNs692 : ∀ j, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j)) + primeIntegralPrimeDef_2 p (sumDef_426 U γ j) ≤ primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A j)) := by
      intro j
      unfold primeIntegralPrimeDef_2
      rw [← integral_add (matrix_linear_exists_lem_1090 (ConvexMeasureNs2072.convex_measure_eq_lem_7328 hC j)) (matrix_linear_exists_lem_1090 (h_step_hyp_4884 j))]
      refine integral_mono ((matrix_linear_exists_lem_1090 (ConvexMeasureNs2072.convex_measure_eq_lem_7328 hC j)).add (matrix_linear_exists_lem_1090 (h_step_hyp_4884 j)))
        (matrix_linear_exists_lem_1090 (ConvexMeasureNs2072.convex_measure_eq_lem_7328 hA j)) fun μ => ?_
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        have h1 := convex_measure_le_of_disjoint_lem_4 (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + sumDef_426 U γ j μ ≤ A j μ :=
          calc C j μ + sumDef_426 U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, prime_disjoint_eq_zero_lem _ _ hμ']
    have PolynomialRingsNs1472 : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), primeIntegralPrimeDef_2 p (sumDef_426 U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => h_step_hyp_51620 m (Finset.mem_range.1 hm).le _
    have h_measurable_hyp_72 : mass_2 p n φ = mass_2 p n C - ∑ m ∈ Finset.range n, (m : ℝ) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
      unfold mass_2
      rw [← PolynomialRingsNs1472, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [MatrixLinearNs1284 j]; ring
    have h_measurable_hyp_14 : mass_2 p n C + ∑ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (sumDef_426 U γ m) ≤ mass_2 p n A := by
      unfold mass_2
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => PolynomialRingsNs692 j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) +
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [MatrixLinearNs1124, hsplit, h_measurable_hyp_72]
    linarith
  have h1 := convex_measure_le_lem_3684 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W))
    (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • zmodDef_20 S n N' (U q.2) q.1 E₁ E₂)
    (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := abs_sum_le_lem_160 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • zmodDef_20 S n N' (U q.2) q.1 E₁ E₂
  simp only [convex_measure_eq_lem_5064] at h2
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4082] at h1
  have h3 := val_fld_5684 φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [convex_measure_eq_lem_500] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(mass_2 p n (IsPrimeZmodLtPred4 (q.1 + 1) (artinGaloisDef_1432 (U q.2))) + mass_2 p n (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (h_step_hyp_22144 (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end AnalyticZeroFree.Cone.ConvexMeasureNs794
