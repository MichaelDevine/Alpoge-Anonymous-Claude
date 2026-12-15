module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
public import Proofs.PolynomialRings.WittSubspaceNs402CoreArithmeticNs3686
public import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Corollaries.CoreArithmeticNs2632
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Corollaries.CoreArithmeticNs1128

def coreArithmeticDef_264 : ℕ → ℕ := jump^[6] coreArithmeticDef_2840

def coreArithmeticDef_2122 : ℕ → ℕ := jump^[7] coreArithmeticDef_2614

def IsAbsEqPred50 : Prop := ∀ G G' : ℕ → ℕ, CoreArithmeticNs78 1 G G' →
  ((IsMvpolyPolyInfPlaceNeZeroPred4 G fun g d => G (g + d)) → IsWittSubspaceEqPred96 G') ∧ (IsMvpolyPolyInfPlaceLePred G G → IsWittSubspaceLePred134 G')

theorem core_arithmetic_le_lem_2766 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : ∀ i, CoreArithmeticNs3170 (jump^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (core_arithmetic_eq_lem_4820 _ (core_arithmetic_le_lem_2766 h i)).2.2.1

theorem witt_subspace_prop_lem_260 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (i k j : ℕ) : CoreArithmeticNs78 k (jump^[i] G) (jump^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (core_arithmetic_eq_lem_4820 _ (core_arithmetic_le_lem_2766 h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem computable_eq_lem_994 (c : IsComputableEqPred2) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (jump^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (computable_eq_lem_994 c h i)

theorem core_arithmetic_prop_lem_1022 (c : IsComputableEqPred2) (e : IsComputableEqPred30) (fibre : IsAbsEqPred50) (core_arithmetic_eq_lem_7248 : Curves.IsWittSubspaceEqPred988)
    (integral : Integral.IsWittSubspaceEqPred988) : Computable coreArithmeticDef_264 ∧ Curves.DiscrFinrankLogStruct32 coreArithmeticDef_264 ∧
      Integral.IsPrimeNcardAbsNeZeroPred (coreArithmeticDef_264 0) ∧ Integral.DiscrFinrankLogStruct10 coreArithmeticDef_264 ∧ Integral.IsCoprimeNcardCoeffLePred coreArithmeticDef_264 := by
  have f : IsWittSubspaceEqPred96 (jump^[1] coreArithmeticDef_2840) :=
    (fibre _ _ (witt_subspace_prop_lem_260 e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_eq_lem_994 c e.2.1 6, (core_arithmetic_eq_lem_7248 _ _ (witt_subspace_prop_lem_260 e.1 1 5 0)).1 f,
    (integral _ _ (witt_subspace_prop_lem_260 e.1 1 1 4)).1 f⟩

theorem core_arithmetic_prop_lem_1302 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (frames : IsMvpolyPolyInfPlaceLePred G G) (fibre : IsAbsEqPred50)
    (core_arithmetic_eq_lem_7248 : Curves.IsWittSubspaceEqPred988) (integral : Integral.IsWittSubspaceEqPred988) (prop_fld_2290 : WittSubspaceNs402.IsWittSubspaceEqPred988) :
    Curves.FinrankNcardStruct2 (jump^[7] G) ∧ Curves.IsFinrankNcardAbsEqZeroPred (jump^[7] G) ∧
      Integral.FinrankNcardStruct (jump^[7] G) ∧ Integral.IsFinrankNcardAbsNeZeroPred (jump^[7] G) ∧
      WittSubspaceNs402.CoreArithmeticNs3686 (jump^[7] G 0) ∧ WittSubspaceNs402.CoreArithmeticNs2032 (jump^[7] G 0) := by
  have j₁ : CoreArithmeticNs78 1 G (jump^[1] G) := witt_subspace_prop_lem_260 h 0 1 0
  have h_step_hyp_6280 : CoreArithmeticNs78 1 G (jump^[6] G) := witt_subspace_prop_lem_260 h 0 1 5
  have h_step_hyp_1334 : CoreArithmeticNs78 5 (jump^[1] G) (jump^[6] G) := witt_subspace_prop_lem_260 h 1 5 0
  have h_step_hyp_29718 : CoreArithmeticNs78 5 (jump^[1] G) (jump^[7] G) := witt_subspace_prop_lem_260 h 1 5 1
  have h_step_hyp_30320 : CoreArithmeticNs78 1 (jump^[6] G) (jump^[7] G) := witt_subspace_prop_lem_260 h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ h_step_hyp_6280).2 frames
  have c₆ := (core_arithmetic_eq_lem_7248 _ _ h_step_hyp_1334).2 f₁
  have h_le_hyp_1694 := (core_arithmetic_eq_lem_7248 _ _ h_step_hyp_29718).2 f₁
  have i₇ := integral _ _ h_step_hyp_30320
  exact ⟨h_le_hyp_1694.1, h_le_hyp_1694.2, i₇.2.1 f₆, i₇.2.2 c₆.2, prop_fld_2290 _ _ h_step_hyp_30320 f₆ c₆.1 c₆.2⟩

theorem core_arithmetic_prop_lem_1570 (c : IsComputableEqPred2) (e : IsComputableEqPred54) (fibre : IsAbsEqPred50) (core_arithmetic_eq_lem_7248 : Curves.IsWittSubspaceEqPred988)
    (integral : Integral.IsWittSubspaceEqPred988) (prop_fld_2290 : WittSubspaceNs402.IsWittSubspaceEqPred988) : Computable coreArithmeticDef_2122 ∧
      Curves.FinrankNcardStruct2 coreArithmeticDef_2122 ∧ Curves.IsFinrankNcardAbsEqZeroPred coreArithmeticDef_2122 ∧
      Integral.FinrankNcardStruct coreArithmeticDef_2122 ∧ Integral.IsFinrankNcardAbsNeZeroPred coreArithmeticDef_2122 ∧
      WittSubspaceNs402.CoreArithmeticNs3686 (coreArithmeticDef_2122 0) ∧ WittSubspaceNs402.CoreArithmeticNs2032 (coreArithmeticDef_2122 0) := by
  unfold coreArithmeticDef_2122
  exact ⟨computable_eq_lem_994 c e.2.1 7, core_arithmetic_prop_lem_1302 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre core_arithmetic_eq_lem_7248 integral prop_fld_2290⟩

end Corollaries.CoreArithmeticNs2632
