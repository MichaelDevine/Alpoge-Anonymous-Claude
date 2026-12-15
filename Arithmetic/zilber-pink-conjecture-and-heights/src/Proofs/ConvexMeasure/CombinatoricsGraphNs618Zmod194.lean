module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeDisjointEq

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

def zmodDef_194 (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (matrix_linear_eq_lem_80 p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (matrix_linear_eq_lem_80 p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def zmodDef_358 (S : WittSubspaceNs1120 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : towerBound → ZMod (p ^ n)) : CurveReduction p W.M :=
  zmodDef_332 S n N' U (matrixLinearDef_1294 n U A C) (IsSumLtPred20 n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem convex_measure_prop_of_measurable_lem_56 (hW : IsConvexMeasureIffPred8) {V : Set ℝ} (hV : MeasurableSet V) (h_step_hyp_58730 : V ⊆ matrix_linear_eq_lem_80 p) {j : ℕ}
    (hj : j ≤ n) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j (artinGaloisDef_1432 V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [IsPrimeZmodLtPred4]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [IsPrimeZmodLtPred4]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := h_step_hyp_58730 hμ
        rw [hW.1 p] at h
        simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [IsPrimeZmodLtPred4]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [IsPrimeZmodLtPred4]
    rw [if_neg (by omega)]

theorem convex_measure_eq_zero_lem_88 {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ matrix_linear_eq_lem_80 p) ∧ ∀ m, n ≤ m → matrixLinearDef_1294 n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, h_le_hyp_15048, hsub⟩ := hlo i
    exact lt_of_lt_of_le h_le_hyp_15048 (hsub hμ).1
  · funext i
    simp [matrixLinearDef_1294, not_lt.2 hm]

omit [Fintype J] in
theorem abs_le_of_measurable_lem_6 (hW : IsConvexMeasureIffPred8) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (zmodDef_194 p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |zmodDef_194 p n A C ρ k μ| ≤ B := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
  obtain ⟨IsMatrixPrimeNormExistsPred4, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [zmodDef_194, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) h_step_hyp_47430,
      core_arithmetic_mem_lem_582 + IsMatrixPrimeNormExistsPred4, fun μ => ?_⟩
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ core_arithmetic_mem_lem_582 := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ IsMatrixPrimeNormExistsPred4 := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h_deriv_hyp_28 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [zmodDef_194, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real h_step_hyp_47430, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem convex_measure_prop_of_measurable_card_lem_16 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) : (zmodDef_358 S n N' U A C E₁ E₂).ConvexMeasureNs310 := by
  obtain ⟨hpos, hUI, hγ⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  exact (zmod_prop_of_measurable_disjoint_lem S hW hN' hE hU.1 hU.2.1 hUI (matrixLinearDef_1294 n U A C) hγ
    (convex_measure_prop_of_measurable_disjoint_lem_2 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem convex_measure_prop_of_measurable_card_lem_18 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) :
    ∀ s : OnePoint (AlgClosureLoc6 p), ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) ((zmodDef_358 S n N' U A C E₁ E₂).convex_measure_eq_lem_120 s) := by
  obtain ⟨hpos, hUI, hγ⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  exact (zmod_prop_of_measurable_disjoint_lem S hW hN' hE hU.1 hU.2.1 hUI (matrixLinearDef_1294 n U A C) hγ
    (convex_measure_prop_of_measurable_disjoint_lem_2 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem convex_measure_prop_of_measurable_card_lem_26 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) :
    ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (zmodDef_358 S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have val_fld_5684 : ∀ {b e : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n b → ConvexMeasureNs1910 n e → ∀ w,
      0 ≤ tensorLiouvilleDef_126 u (zmodDef_164 S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE w).1
    simp only [zmodDef_164, convexMeasureDef_462]
    have h1 := core_arithmetic_lt_lem_72 S hb (MatrixLinearNs1134.computable_eq_lem_10 hl) hu
    have h2 := core_arithmetic_lt_lem_72 S he (MatrixLinearNs1134.snd hl) hu
    rw [convex_measure_eq_lem_500] at h1 h2
    linarith [convex_measure_le_lem_3684 u (primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ w)) (primeZmodDef_20 S n e (absZmodDef_26 E₁ E₂ w))]
  unfold zmodDef_358 zmodDef_332
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (abs_sum_le_lem_160 _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [convex_measure_eq_lem_5064]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := card_sum_le_of_measurable_lem_2 S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => val_fld_5684 ?_ ?_ w)) hg
    · exact convex_measure_prop_of_measurable_lem_56 hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact convex_measure_prop_of_measurable_lem_56 hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [ConvexMeasureNs1422.convex_measure_eq_lem_4082]
    exact val_fld_5684 hφ hφ _

theorem sum_le_lem_1162 {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → ConvexMeasureNs1422 Λ M) : (core_arithmetic_prop_lem_1546 t ξ).PolynomialRingsNs64 ≤ ∑ i ∈ t, (ξ i).PolynomialRingsNs64 := by
  have h0 : (0 : ConvexMeasureNs1422 Λ M).PolynomialRingsNs64 = 0 := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : ConvexMeasureNs1422 Λ M), ConvexMeasureNs1422.sum_eq_lem_966]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : ConvexMeasureNs1422 Λ M).PolynomialRingsNs64 ≤ (l.map fun i => (ξ i).PolynomialRingsNs64).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (ConvexMeasureNs1422.convex_measure_le_lem_2572 _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem convex_measure_prop_of_measurable_card_lem_12 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) :
    (zmodDef_358 S n N' U A C E₁ E₂).matrix_linear_le_lem_12 ≤ ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := by
  classical
  haveI hfm : IsFiniteMeasure (zmodDef_38 p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold zmodDef_38
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂).ConvexMeasureNs310 :=
    fun q hq => convex_measure_prop_of_measurable_card_lem S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have h_eq_hyp_986 : (zmodDef_358 S n N' U A C E₁ E₂).PolynomialRingsNs64 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (matrixLinearDef_1294 n U A C q.1 q.2 : ENNReal) * (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂).PolynomialRingsNs64 := by
    unfold zmodDef_358 zmodDef_332
    refine (ConvexMeasureNs1422.convex_measure_le_lem_2572 _ _).trans ?_
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_86, add_zero]
    exact (sum_le_lem_1162 _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ConvexMeasureNs1422.sum_eq_lem_966 _ _))
  have coeff_ne_zero_of_val_lem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (matrixLinearDef_1294 n U A C q.1 q.2 : ENNReal) * (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂).PolynomialRingsNs64 ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (zmodDef_358 S n N' U A C E₁ E₂).matrix_linear_le_lem_12 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂).matrix_linear_le_lem_12 := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 coeff_ne_zero_of_val_lem) h_eq_hyp_986
    rw [ENNReal.toReal_sum coeff_ne_zero_of_val_lem] at h
    simpa only [ConvexMeasureNs1422.matrix_linear_le_lem_12, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂).matrix_linear_le_lem_12 ≤
        (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U q.2)) (artinGaloisDef_1432 (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := card_le_of_measurable_lem_2 S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have h_le_hyp_9302 : 0 ≤ primeIntegralPrimeDef p (artinGaloisDef_1432 (U q.2)) (artinGaloisDef_1432 (U q.2)) := by
      unfold primeIntegralPrimeDef
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have val_fld_1074 : ∀ i μ, (artinGaloisDef_1432 (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U i)) (artinGaloisDef_1432 (U i)) ≤
      ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (artinGaloisDef_1432 (U i) μ : ℝ) * artinGaloisDef_1432 (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (matrixLinearDef_1294 n U A C m i : ℝ) * ((artinGaloisDef_1432 (U i) μ : ℝ) * artinGaloisDef_1432 (U i) μ)) (zmodDef_38 p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (val_fld_1074 i μ) (val_fld_1074 i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have matrix_linear_exists_lem_288 : ∀ μ, ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * ((artinGaloisDef_1432 (U i) μ : ℝ) * artinGaloisDef_1432 (U i) μ) =
        (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold sumDef_426
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
        ring
      · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
    have witt_subspace_eq_zero_lem_174 : ∀ μ, μ ∉ matrix_linear_eq_lem_80 p → (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [prime_disjoint_eq_zero_lem _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
    obtain ⟨IsMatrixPrimeNormExistsPred4, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (zmodDef_38 p) := by
      refine Integrable.of_bound (((measurable_prop_lem_38 hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((core_arithmetic_mem_lem_582 : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := convex_measure_le_of_disjoint_lem_4 (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) ≤ core_arithmetic_mem_lem_582 := by
          have : sumDef_426 U (matrixLinearDef_1294 n U A C) m μ ≤ core_arithmetic_mem_lem_582 := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [witt_subspace_eq_zero_lem_174 μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((core_arithmetic_mem_lem_582 : ℝ) + IsMatrixPrimeNormExistsPred4) * p) ((ae_restrict_iff' h_step_hyp_47430).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ core_arithmetic_mem_lem_582 := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ IsMatrixPrimeNormExistsPred4 := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h_deriv_hyp_28 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ core_arithmetic_mem_lem_582 + IsMatrixPrimeNormExistsPred4 := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U i)) (artinGaloisDef_1432 (U i))
        = ∫ μ, ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * ((artinGaloisDef_1432 (U i) μ : ℝ) * artinGaloisDef_1432 (U i) μ) ∂zmodDef_38 p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂zmodDef_38 p :=
          integral_congr_ae (ae_of_all _ matrix_linear_exists_lem_288)
      _ = ∫ μ in matrix_linear_eq_lem_80 p, (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂zmodDef_38 p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero witt_subspace_eq_zero_lem_174).symm
      _ ≤ ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int h_step_hyp_47430 fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := convex_measure_le_of_disjoint_lem_4 (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (sumDef_426 U (matrixLinearDef_1294 n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (zmodDef_358 S n N' U A C E₁ E₂).matrix_linear_le_lem_12
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂).matrix_linear_le_lem_12 := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U q.2)) (artinGaloisDef_1432 (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 (U i)) (artinGaloisDef_1432 (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p :=
          Finset.sum_le_sum fun m _ => h3 m

end AnalyticZeroFree.Cone.ConvexMeasureNs794
