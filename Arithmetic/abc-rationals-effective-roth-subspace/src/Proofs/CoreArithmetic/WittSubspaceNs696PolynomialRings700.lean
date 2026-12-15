import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
section

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
def polynomialRingsDef_700 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38 (kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840) C₃ C₇ Cₛ h_step_hyp_44312

def coreArithmeticDef_312 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 h_step_hyp_45746 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  sumDef_204 (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312) h_step_hyp_45746

theorem core_arithmetic_prop_lem_2054 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 : ℕ → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred276) (h_step_hyp_52572 : IsWittSubspaceEqPred614) (h₁ :
        IsInfPlaceFinPlaceExistsPred) (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃)
    (h₄ : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hCB : MatrixStruct78) (h_step_hyp_44440 : MatrixDetProdStruct10) (h_step_hyp_40914 :
        MatrixDetProdStruct6)
    (h_log_height_hyp_58 : LinIndepCardStruct2) (h₇ : IsInfPlaceFinPlaceFinrankLePred C₇) (h_step_hyp_3308 : IsSubmoduleLePred6) (hN :
        IsSubmoduleExistsPred44) (hS : IsFinrankLogExistsPred2 Cₛ)
    (hP : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) : IsWittSubspaceLePred138 (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312) :=
  h_step_hyp_52572 _ C₃ C₇ Cₛ h_step_hyp_44312 h₁ h₃ h₇ h_step_hyp_3308 hN hS hP (h_le_hyp_930 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 hH h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58)

theorem core_arithmetic_prop_lem_3820 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 h_step_hyp_45746 : ℕ → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred276) (h_step_hyp_52572 : IsWittSubspaceEqPred614) (h₁ :
        IsInfPlaceFinPlaceExistsPred) (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃)
    (h₄ : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hCB : MatrixStruct78) (h_step_hyp_44440 : MatrixDetProdStruct10) (h_step_hyp_40914 :
        MatrixDetProdStruct6)
    (h_log_height_hyp_58 : LinIndepCardStruct2) (h₇ : IsInfPlaceFinPlaceFinrankLePred C₇) (h_step_hyp_3308 : IsSubmoduleLePred6) (hN :
        IsSubmoduleExistsPred44) (hS : IsFinrankLogExistsPred2 Cₛ)
    (hP : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) (hQ : IsWittSubspaceEqPred1364) (hG : IsGaloisDiscrFinrankExistsPred2 h_step_hyp_45746) (hB :
        WittSubspaceStruct24)
    (hGH : WittSubspaceStruct334) (hT : FinrankLogStruct2) : IsWittSubspaceLePred64 (coreArithmeticDef_312 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312
        h_step_hyp_45746) :=
  hQ _ h_step_hyp_45746 (core_arithmetic_prop_lem_2054 hH h_le_hyp_930 h_step_hyp_52572 h₁ h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 h₇ h_step_hyp_3308 hN hS hP) hG hB hGH hT

end ExplicitBounds.WittSubspaceNs696
