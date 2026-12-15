module
public import Proofs.ArtinGalois.CurvesCoreArithmetic2678
public import Proofs.CoreArithmetic.CoreArithmeticNs2632CoreArithmetic264
public import Proofs.CoreArithmetic.CurvesDiscrFinrankLog
public import Proofs.AbelianHeights.CurvesLogHeightLePart4

@[expose] public section

namespace Corollaries.CoreArithmeticNs2632
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Corollaries.CoreArithmeticNs1128

theorem core_arithmetic_eq_lem_16028 : Curves.IsWittSubspaceEqPred988 := Curves.core_arithmetic_prop_lem_2678

theorem computable_eq_lem_668 : Curves.AbelianHeightsNs72 := Curves.abelian_heights_eq_lem_2386

theorem computable_prop_lem_8 (c : IsComputableEqPred2) (e : IsComputableEqPred30) (fibre : IsAbsEqPred50) :
    Computable coreArithmeticDef_264 ∧ Curves.DiscrFinrankLogStruct32 coreArithmeticDef_264 := by
  have f : IsWittSubspaceEqPred96 (jump^[1] coreArithmeticDef_2840) :=
    (fibre _ _ (witt_subspace_prop_lem_260 e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_eq_lem_994 c e.2.1 6, (Curves.core_arithmetic_prop_lem_2678 _ _ (witt_subspace_prop_lem_260 e.1 1 5 0)).1 f⟩

theorem core_arithmetic_prop_lem_2550 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (frames : IsMvpolyPolyInfPlaceLePred G G) (fibre : IsAbsEqPred50) :
    Curves.FinrankNcardStruct2 (jump^[7] G) ∧ Curves.IsFinrankNcardAbsEqZeroPred (jump^[7] G) := by
  have j₁ : CoreArithmeticNs78 1 G (jump^[1] G) := witt_subspace_prop_lem_260 h 0 1 0
  have h_step_hyp_29718 : CoreArithmeticNs78 5 (jump^[1] G) (jump^[7] G) := witt_subspace_prop_lem_260 h 1 5 1
  exact (Curves.core_arithmetic_prop_lem_2678 _ _ h_step_hyp_29718).2 ((fibre _ _ j₁).2 frames)

theorem computable_prop_lem_56 (c : IsComputableEqPred2) (e : IsComputableEqPred54) (fibre : IsAbsEqPred50) :
    Computable coreArithmeticDef_2122 ∧ Curves.FinrankNcardStruct2 coreArithmeticDef_2122 ∧ Curves.IsFinrankNcardAbsEqZeroPred coreArithmeticDef_2122 := by
  unfold coreArithmeticDef_2122
  exact ⟨computable_eq_lem_994 c e.2.1 7, core_arithmetic_prop_lem_2550 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem computable_prop_lem_36 (c : IsComputableEqPred2) (e : IsComputableEqPred30) (fibre : IsAbsEqPred50)
    (integral : Integral.IsWittSubspaceEqPred988) : Computable coreArithmeticDef_264 ∧ Curves.DiscrFinrankLogStruct32 coreArithmeticDef_264 ∧
      Integral.IsPrimeNcardAbsNeZeroPred (coreArithmeticDef_264 0) ∧ Integral.DiscrFinrankLogStruct10 coreArithmeticDef_264 ∧
        Integral.IsCoprimeNcardCoeffLePred coreArithmeticDef_264 :=
  core_arithmetic_prop_lem_1022 c e fibre Curves.core_arithmetic_prop_lem_2678 integral

theorem computable_prop_lem (c : IsComputableEqPred2) (e : IsComputableEqPred54) (fibre : IsAbsEqPred50)
    (integral : Integral.IsWittSubspaceEqPred988) (prop_fld_2290 : WittSubspaceNs402.IsWittSubspaceEqPred988) : Computable coreArithmeticDef_2122 ∧
      Curves.FinrankNcardStruct2 coreArithmeticDef_2122 ∧ Curves.IsFinrankNcardAbsEqZeroPred coreArithmeticDef_2122 ∧
      Integral.FinrankNcardStruct coreArithmeticDef_2122 ∧ Integral.IsFinrankNcardAbsNeZeroPred coreArithmeticDef_2122 ∧
      WittSubspaceNs402.CoreArithmeticNs3686 (coreArithmeticDef_2122 0) ∧ WittSubspaceNs402.CoreArithmeticNs2032 (coreArithmeticDef_2122 0) :=
  core_arithmetic_prop_lem_1570 c e fibre Curves.core_arithmetic_prop_lem_2678 integral prop_fld_2290

end Corollaries.CoreArithmeticNs2632
