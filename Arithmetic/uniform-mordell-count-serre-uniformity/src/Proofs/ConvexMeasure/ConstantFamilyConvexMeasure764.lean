import Proofs.ConvexMeasure.ConstantFamilyPrimeZmodLe

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

theorem convex_measure_prop_lem_764 (h1 : IsConvexMeasureEqPred98) (h2 : IsConvexMeasureEqPred176) (h3 : IsConvexMeasureEqPred94) (h4 : IsConvexMeasureEqPred124) (h5 : IsConvexMeasureEqPred126) (core_arithmetic_eq_lem_23628 : IsConvexMeasureEqPred108)
    (h7 : IsConvexMeasureEqPred244) (h_dvd_hyp_98 : IsConvexMeasureEqPred116) (h_eq_hyp_32 : IsConvexMeasureEqPred4) (h_step_hyp_48100 : IsConvexMeasureEqPred12) (h_step_hyp_13094 : IsConvexMeasureEqPred34) (h12 : IsConvexMeasureEqPred114) : ConvexMeasureStruct126 := by
  have polynomial_rings_eq_lem_1228 : CardStruct26 := h1
  have matrix_deriv_coeff_eq_lem : NcardStruct2 := h3 polynomial_rings_eq_lem_1228
  have cl : CardNcardStruct := h4 polynomial_rings_eq_lem_1228
  have la : CardStruct132 := h5 polynomial_rings_eq_lem_1228
  have cn : CardStruct12 := core_arithmetic_eq_lem_23628 la
  have tot : CardAbsStruct2 := h7 matrix_deriv_coeff_eq_lem
  have h_step_hyp_45248 : ConvexMeasureStruct72 := h_dvd_hyp_98 cl
  have submoduleDef_226 : ConvexMeasureStruct136 := h_eq_hyp_32 tot h_step_hyp_45248
  have lt : ConvexMeasureStruct50 := h_step_hyp_48100 submoduleDef_226 la cn
  have lc : ConvexMeasureStruct104 := h_step_hyp_13094 submoduleDef_226 tot cn
  have gen : ConvexMeasureStruct54 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @submoduleDef_226 @tot dep

theorem convex_measure_prop_lem_1592 (h0 : G.PrimeZmodStruct) (h1 : IsConvexMeasureEqPred98) (h2 : IsConvexMeasureEqPred176) (h3 : IsConvexMeasureEqPred94) (h4 : IsConvexMeasureEqPred124) (h5 : IsConvexMeasureEqPred126) (core_arithmetic_eq_lem_23628 : IsConvexMeasureEqPred108)
    (h7 : IsConvexMeasureEqPred244) (h_dvd_hyp_98 : IsConvexMeasureEqPred116) (h_eq_hyp_32 : IsConvexMeasureEqPred4) (h_step_hyp_48100 : IsConvexMeasureEqPred12) (h_step_hyp_13094 : IsConvexMeasureEqPred34) (h12 : IsConvexMeasureEqPred114) (h13 : CardStruct82)
    (h_step_hyp_27294 : IsConvexMeasureExistsPred92) (h_norm_lt_hyp_10 : IsConvexMeasureLePred14) (h_norm_lt_hyp_22 : IsConvexMeasureEqPred196) (h_le_hyp_4630 : IsConvexMeasureLePred56) (h_step_hyp_41014 : IsComputableEqPred70) : Arithmetic2.E.IsComputableMonoExistsPred2 := by
  have h_step_hyp_26392 : ConvexMeasureStruct126 := convex_measure_prop_lem_764 h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12
  have hnum : IsConvexMeasureLePred96 := h_norm_lt_hyp_22 h_norm_lt_hyp_10
  refine ⟨comparisonConstantDiagonal, h_step_hyp_41014, fun a c hac => h_le_hyp_4630 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 coeff_ne_zero_of_val_lem) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact le_trans (h_lin_indep_not_hyp l).1 (h_lin_indep_not_hyp l).2
  haveI : Nonempty (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩
  have hb1 : 1 ≤ absDef dep := Fintype.card_pos
  have h_le_hyp_774 : absDef dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc absDef dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have h_step_hyp_30152 : ∀ β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep, MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨hε0, prop_fld_734, h_step_hyp_28202, h_le_hyp_14570⟩ := h_norm_lt_hyp_10.2 (absDef dep) k hk
  obtain ⟨val_fld_5594, -⟩ := h_norm_lt_hyp_10.1 (absDef dep) hb1
  obtain ⟨-, hN, hAF, h_step_hyp_31844, h_le_hyp_18⟩ := hnum (absDef dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) := (hnum (absDef dep) n k hb1 hn1 hk).1
  obtain ⟨hA, core_arithmetic_eq_lem_15176, par⟩ := h13 (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) (MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep) n
    (coreArithmeticDef_2348 (absDef dep) k) hε0 h_step_hyp_28202 hn1 h_step_hyp_30152
  have core := h_step_hyp_27294 h0 dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hk (coreArithmeticDef_2894 (absDef dep)) (coreArithmeticDef_2348 (absDef dep) k) hε0 val_fld_5594 (h_step_hyp_26392 dep) prop_fld_734 h_step_hyp_28202 h_le_hyp_14570
    (logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) (sqrtDef_12 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k))
    (coreArithmeticDef_748 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) (coreArithmeticDef_2326 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) hA core_arithmetic_eq_lem_15176 par
  have hmono : (comparisonConstant (absDef dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast h_le_hyp_4630 _ _ _ _ _ _ h_le_hyp_774 hn le_rfl
  refine ⟨⟨logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k), coreArithmeticDef_2348 (absDef dep) k, hA, hε0⟩, hAF.trans hmono, prop_fld_734, ?_, ?_, ?_⟩
  · show coreArithmeticDef_2348 (absDef dep) k / logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (coreArithmeticDef_2348 (absDef dep) k / logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_le_hyp_18.trans hmono).trans hσ
    obtain ⟨hl, h_sum_hyp_72⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_sum_hyp_72⟩
    calc (1 : ℝ) ≤ comparisonConstant (absDef dep) n k * (coreArithmeticDef_748 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) / 2) := h_step_hyp_31844
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic2.E.ConstantFamily
