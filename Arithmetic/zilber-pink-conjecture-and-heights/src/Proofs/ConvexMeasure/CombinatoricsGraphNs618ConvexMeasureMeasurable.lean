module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart13
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralLe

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

theorem convex_measure_prop_of_measurable_card_lem_6 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (artinGaloisDef_1574 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → towerBound → ZMod (p ^ n)), (∀ v ∈ N, ConvexMeasureNs2250 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) + linearRecurrenceDef_38 (artinGaloisDef_1574 v)) C +
            ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 (artinGaloisDef_1574 v) m + ρ (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p - N.card * δ ≤
        ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
          (fun v => primeZmodDef_20 S n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
            primeZmodDef_20 S n (linearRecurrenceDef_38 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (zmodDef_358 S n N' U A C E₁ E₂) := by
  obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
  choose MatrixLinearNs2072 hBc using fun j => (h_step_hyp_17692 j).2.1
  set h_step_hyp_60010 : ℝ≥0 := ∑ j, MatrixLinearNs2072 j with h_step_hyp_52508
  have h_le_hyp_8136 : ∀ j m μ, linearRecurrenceDef_38 j m μ ≤ h_step_hyp_60010 := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := MatrixLinearNs2072) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (zmodDef_38 p).real Set.univ with h_step_hyp_38916
  have h_le_hyp_6862 : 0 ≤ Λ := measureReal_nonneg
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have prop_fld_734 : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ schemes_curves_mem_lem_272
  set ArtinGaloisStruct496 : ℝ := (1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) + (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2 with h_step_hyp_59458
  set WittSubspaceNs754 : ℝ := n * (h_step_hyp_60010 * p * Λ + ArtinGaloisStruct496 * Λ) with h_step_hyp_5176
  have h_step_hyp_13734 : 0 ≤ WittSubspaceNs754 := by positivity
  refine ⟨δ / (WittSubspaceNs754 + 1), by positivity, fun δ' val_fld_4130 h_le_hyp_11244 ι _ U hU N hNN' artinGaloisDef_1574 L L' h_step_hyp_57816 => ?_⟩
  have h_sum_hyp_8 : δ' * WittSubspaceNs754 ≤ δ := by
    calc δ' * WittSubspaceNs754 ≤ δ / (WittSubspaceNs754 + 1) * WittSubspaceNs754 := mul_le_mul_of_nonneg_right h_le_hyp_11244 h_step_hyp_13734
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have h_step_hyp_47430 : ∀ μ ∈ matrix_linear_eq_lem_80 p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have h_measurable_hyp_32 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = v := fun v =>
    Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective v
  unfold zmodDef_358
  refine le_trans ?_ ((zmod_prop_of_measurable_disjoint_lem S hW hN' hE hU.1 hU.2.1 hUI (matrixLinearDef_1294 n U A C) hγ hφ).2.2.2
    (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) _)
  set IsCoeffExistsPred14 : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with h_step_hyp_59236
  set MatrixLinearNs2718 : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) + linearRecurrenceDef_38 (artinGaloisDef_1574 v)) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) +
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 (artinGaloisDef_1574 v) q.1)) (artinGaloisDef_1432 (U q.2)) +
      ((⨅ μ : U q.2, ρ (artinGaloisDef_1574 v) q.1 μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U q.2)) * IsCoeffExistsPred14 with h_step_hyp_16686
  have h_step_hyp_22144 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, MatrixLinearNs2718 v q - primeIntegralPrimeDef p (artinGaloisDef_1432 (U q.2)) (artinGaloisDef_1432 (U q.2))) ≤
        (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
          (fun v => primeZmodDef_20 S n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
              (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
            primeZmodDef_20 S n (linearRecurrenceDef_38 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
              (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ matrixLinearDef_1294 n U A C m i from zero_le) with h0 | h_lt_hyp_1972
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
    rw [Finset.sum_map]
    have matrix_linear_eq_lem_5466 := card_le_of_measurable_lem_2 S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ primeIntegralPrimeDef p (artinGaloisDef_1432 (U i)) (artinGaloisDef_1432 (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have h_le_hyp_3794 : (zmodDef_20 S n N' (U i) m E₁ E₂).matrix_linear_le_lem_12 ≤ primeIntegralPrimeDef p (artinGaloisDef_1432 (U i)) (artinGaloisDef_1432 (U i)) := by
      refine matrix_linear_eq_lem_5466.trans ?_
      nlinarith
    have core_arithmetic_eq_lem_15176 : ∀ v ∈ N, MatrixLinearNs2718 v (m, i) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
        (primeZmodDef_20 S n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v))))
            (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v))) ⊞₂
          primeZmodDef_20 S n (linearRecurrenceDef_38 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v))))
            (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v))))
        (zmodDef_20 S n N' (U i) m E₁ E₂) := by
      intro v core_arithmetic_eq_lem_15176
      rw [hinv v]
      obtain ⟨lo, hlo, h_subset_hyp_240⟩ := hU.2.2.2.1 i
      refine convex_measure_prop_of_measurable_card_lem_22 S hW hN' hE (hU.1 i) (hUI i) hlo val_fld_4130.le h_subset_hyp_240 hm
        (Finset.disjoint_left.1 hNN' core_arithmetic_eq_lem_15176) (h_step_hyp_57816 v core_arithmetic_eq_lem_15176) (haJ _) (h_step_hyp_17692 _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine h_mem_hyp_3336 _ m μ (hUI i hμ) ?_
        have h1 := convex_measure_le_lem_4332 (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < matrixLinearDef_1294 n U A C m i * μ.toNNReal :=
          mul_pos h_lt_hyp_1972 (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases h_mem_hyp_3848 (artinGaloisDef_1574 v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum core_arithmetic_eq_lem_15176
    simp only [MatrixLinearNs2718] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) + linearRecurrenceDef_38 (artinGaloisDef_1574 v)) (IsSumLtPred20 n U A C) ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
          (fun v => primeZmodDef_20 S n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
              (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
            primeZmodDef_20 S n (linearRecurrenceDef_38 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
              (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
        (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (zmodDef_164 S n (IsSumLtPred20 n U A C) (IsSumLtPred20 n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [ConvexMeasureNs1422.sum_le_lem_1438, Finset.sum_map]
    refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [hinv v]
    have h := sum_le_of_zmod_lem_34 S (haJ (artinGaloisDef_1574 v)) (h_step_hyp_17692 (artinGaloisDef_1574 v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (h_step_hyp_57816 v core_arithmetic_eq_lem_15176)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) m ⊓ linearRecurrenceDef_38 (artinGaloisDef_1574 v) m))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSumLtPred20 n U A C m - IsSumLtPred20 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    linarith
  have h_step_hyp_62284 : ∀ v ∈ N,
      matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) + linearRecurrenceDef_38 (artinGaloisDef_1574 v)) C +
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 (artinGaloisDef_1574 v) m + ρ (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
        matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) + linearRecurrenceDef_38 (artinGaloisDef_1574 v)) (IsSumLtPred20 n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * MatrixLinearNs2718 v q + δ :=
    fun v _ => convex_measure_prop_of_measurable_lem_28 hW hA hC hAC hBA h_le_hyp_8136 hρ val_fld_4130.le hU (artinGaloisDef_1574 v) (haJ (artinGaloisDef_1574 v)) (h_step_hyp_17692 (artinGaloisDef_1574 v)) hε0 prop_fld_734 h_sum_hyp_8
  have h_step_hyp_16176 := sum_integral_le_lem_14 hW hA hC hAC hU
  have hsum := Finset.sum_le_sum h_step_hyp_22144
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * MatrixLinearNs2718 v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, MatrixLinearNs2718 v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have val_fld_5684 := Finset.sum_le_sum h_step_hyp_62284
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at val_fld_5684
  linarith

end AnalyticZeroFree.Cone.ConvexMeasureNs794
