module
public import Proofs.WittSubspace.Subspace2InfPlaceFin

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

def polynomialRingsDef_700 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38 (kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840) C₃ C₇ Cₛ h_step_hyp_44312

def coreArithmeticDef_312 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 h_step_hyp_45746 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  sumDef_204 (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312) h_step_hyp_45746

theorem core_arithmetic_prop_lem_2054 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 : ℕ → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred736) (h_step_hyp_52572 : IsWittSubspaceEqPred684) (h₁ : IsInfPlaceFinPlaceExistsPred2) (h₃ : IsInfPlaceFinPlaceFinrankLePred2 C₃)
    (h₄ : IsInfPlaceFinPlaceFinrankLePred8 h_step_hyp_4840) (hCB : MatrixStruct120) (h_step_hyp_44440 : MatrixDetProdStruct4) (h_step_hyp_40914 : MatrixDetProdStruct2)
    (h_log_height_hyp_58 : LinIndepCardStruct4) (h₇ : IsInfPlaceFinPlaceFinrankLePred4 C₇) (h_step_hyp_3308 : IsSubmoduleLePred30) (hN : IsSubmoduleExistsPred10) (hS : IsFinrankLogExistsPred4 Cₛ)
    (hP : IsInfPlaceFinPlaceDiscrExistsPred6 h_step_hyp_44312) : IsWittSubspaceLePred138 (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312) :=
  h_step_hyp_52572 _ C₃ C₇ Cₛ h_step_hyp_44312 h₁ h₃ h₇ h_step_hyp_3308 hN hS hP (h_le_hyp_930 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 hH h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58)

theorem core_arithmetic_prop_lem_3820 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 h_step_hyp_45746 : ℕ → ℕ}
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred736) (h_step_hyp_52572 : IsWittSubspaceEqPred684) (h₁ : IsInfPlaceFinPlaceExistsPred2) (h₃ : IsInfPlaceFinPlaceFinrankLePred2 C₃)
    (h₄ : IsInfPlaceFinPlaceFinrankLePred8 h_step_hyp_4840) (hCB : MatrixStruct120) (h_step_hyp_44440 : MatrixDetProdStruct4) (h_step_hyp_40914 : MatrixDetProdStruct2)
    (h_log_height_hyp_58 : LinIndepCardStruct4) (h₇ : IsInfPlaceFinPlaceFinrankLePred4 C₇) (h_step_hyp_3308 : IsSubmoduleLePred30) (hN : IsSubmoduleExistsPred10) (hS : IsFinrankLogExistsPred4 Cₛ)
    (hP : IsInfPlaceFinPlaceDiscrExistsPred6 h_step_hyp_44312) (hQ : IsWittSubspaceEqPred1330) (hG : IsGaloisDiscrFinrankExistsPred h_step_hyp_45746) (hB : WittSubspaceStruct230)
    (hGH : WittSubspaceStruct106) (hT : FinrankLogStruct14) : IsWittSubspaceLePred64 (coreArithmeticDef_312 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 h_step_hyp_45746) :=
  hQ _ h_step_hyp_45746 (core_arithmetic_prop_lem_2054 hH h_le_hyp_930 h_step_hyp_52572 h₁ h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 h₇ h_step_hyp_3308 hN hS hP) hG hB hGH hT

theorem core_arithmetic_prop_lem_3390 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_step_hyp_44312 : ℕ → ℕ} (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred736) (h_step_hyp_52572 : IsWittSubspaceEqPred684) (h₁ : IsInfPlaceFinPlaceExistsPred2)
    (h₃ : IsInfPlaceFinPlaceFinrankLePred2 C₃) (h₄ : IsInfPlaceFinPlaceFinrankLePred8 h_step_hyp_4840) (hCB : MatrixStruct120) (h_step_hyp_44440 : MatrixDetProdStruct4)
    (h_step_hyp_40914 : MatrixDetProdStruct2) (h_log_height_hyp_58 : LinIndepCardStruct4) (h₇ : IsInfPlaceFinPlaceFinrankLePred4 C₇) (h_step_hyp_3308 : IsSubmoduleLePred30) (hN : IsSubmoduleExistsPred10)
    (hS : IsFinrankLogExistsPred4 Cₛ) (hP : IsInfPlaceFinPlaceDiscrExistsPred6 h_step_hyp_44312) : IsWittSubspaceExistsPred310 := fun n R d t hn =>
  ⟨_, core_arithmetic_prop_lem_2054 hH h_le_hyp_930 h_step_hyp_52572 h₁ h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 h₇ h_step_hyp_3308 hN hS hP n R d t hn⟩

end Arithmetic2.Roth.Subspace2
