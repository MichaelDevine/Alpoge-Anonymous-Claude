import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq
import Proofs.CoreArithmetic.ConstantFamilyMonoAbsLe380
import Proofs.CoreArithmetic.ConstantFamilyCoreArithmetic1968
import Proofs.ConvexMeasure.ConstantFamilyConvexMeasureMeasurable

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm

theorem convex_measure_eq_lem_6618 : IsWittSubspaceEqPred1292 := by
  intro h_norm_lt_hyp_26 ι _ _ dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hι hn
  have hnum : E.ConstantFamily.IsConvexMeasureLePred96 := E.ConstantFamily.core_arithmetic_le_lem_494 E.ConstantFamily.core_arithmetic_eq_lem_24524
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 coeff_ne_zero_of_val_lem) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact le_trans (h_lin_indep_not_hyp l).1 (h_lin_indep_not_hyp l).2
  have : Nonempty (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.absDef dep := Fintype.card_pos
  have h_le_hyp_774 : E.ConstantFamily.absDef dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.absDef dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have h_step_hyp_30152 : ∀ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, artinGaloisDef_1574 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨hε0, prop_fld_734, h_step_hyp_28202, h_le_hyp_14570⟩ := E.ConstantFamily.core_arithmetic_eq_lem_24524.2 (E.ConstantFamily.absDef dep) k hk
  obtain ⟨hA1, hN, hAF, h_step_hyp_31844, h_le_hyp_18⟩ := hnum (E.ConstantFamily.absDef dep) n k hb1 hn1 hk
  obtain ⟨hA, core_arithmetic_eq_lem_15176, par⟩ := E.ConstantFamily.convex_measure_eq_lem_3410 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) n
    (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) hε0 h_step_hyp_28202 hn1 h_step_hyp_30152
  have core := h_norm_lt_hyp_26 dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hk (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) hε0 prop_fld_734 h_step_hyp_28202 h_le_hyp_14570
    (E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    (E.ConstantFamily.sqrtDef_12 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    (E.ConstantFamily.coreArithmeticDef_748 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    (E.ConstantFamily.coreArithmeticDef_2326 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k)) hA core_arithmetic_eq_lem_15176 par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.absDef dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstantDiagonal k := by
    exact_mod_cast E.ConstantFamily.core_arithmetic_eq_zero_lem_218 _ _ _ _ _ _ h_le_hyp_774 hn le_rfl
  refine ⟨⟨E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k), E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k, hA, hε0⟩,
    hAF.trans hmono, prop_fld_734, ?_, ?_, ?_⟩
  · show E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k / E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstantDiagonal k : ℝ) *
      (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k / E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_sum_hyp_72⟩ := core p W ζ ξ σ l Z w y hC hU hw ((h_le_hyp_18.trans hmono).trans hσ) hp
    refine ⟨?_, h_sum_hyp_72⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.absDef dep) n k *
          (E.ConstantFamily.coreArithmeticDef_748 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) / 2) := h_step_hyp_31844
      _ ≤ E.ConstantFamily.comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
