import Proofs.CoreArithmetic.WittSubspaceNs696Kappa39
import Proofs.PolynomialRings.WittSubspaceNs696Kappa29
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
variable {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 : ℕ → ℕ}

def IsComputableEqPred18 : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30 (kappa29 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem computable_eq_lem_520 : Computable wittSubspaceDef_554 :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem (computable_eq_lem_58 4) Computable.id) Computable.id) (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1))

theorem core_arithmetic_prop_of_computable_lem_10
    (h_computable_hyp_4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_34 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h_le_hyp_1694 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_12 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_48 : Computable h_step_hyp_44312)
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136) (hG : IsWittSubspaceEqPred1560) (hE : IsWittSubspaceEqPred1238)
    (h1 : IsInfPlaceFinPlaceExistsPred) (h3 : IsInfPlaceFinPlaceFinrankLePred14 C₃) (he : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hcb :
        MatrixStruct78) (hdm : MatrixDetProdStruct10)
    (hdu : MatrixDetProdStruct6) (hw : LinIndepCardStruct2) (h7 : IsInfPlaceFinPlaceFinrankLePred C₇) (h_mvpoly_poly_hyp_12 :
        IsSubmoduleLePred16) (hn : IsSubmoduleExistsPred44)
    (hs : IsFinrankLogExistsPred2 Cₛ) (hp : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) : IsComputableExistsPred142 :=
  ⟨fun p => polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 p.1 p.2.1 p.2.2.1 p.2.2.2, wittSubspaceDef_554,
    combinatorics_graph_prop_of_computable_lem_4 h_computable_hyp_4 c₃ h_computable_hyp_34 h_le_hyp_1694 h_computable_hyp_12 h_computable_hyp_48 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computable_eq_lem_520, core_arithmetic_prop_lem_3538 hH hG hE h1 h3 he hcb hdm hdu hw h7 h_mvpoly_poly_hyp_12 hn hs hp⟩

theorem core_arithmetic_prop_of_computable_lem_38
    (h_computable_hyp_4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_34 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h_le_hyp_1694 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_12 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_48 : Computable h_step_hyp_44312)
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136) (hG : IsWittSubspaceEqPred1560) (hE : IsWittSubspaceEqPred1238)
    (h1 : IsInfPlaceFinPlaceExistsPred) (h3 : IsInfPlaceFinPlaceFinrankLePred14 C₃) (he : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hcb :
        MatrixStruct78) (hdm : MatrixDetProdStruct10)
    (hdu : MatrixDetProdStruct6) (hw : LinIndepCardStruct2) (h7 : IsInfPlaceFinPlaceFinrankLePred C₇) (h_mvpoly_poly_hyp_12 :
        IsSubmoduleLePred16) (hn : IsSubmoduleExistsPred44)
    (hs : IsFinrankLogExistsPred2 Cₛ) (hp : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) (hF :
        InfPlaceFinPlaceStruct10) : IsComputableExistsPred70 :=
  ⟨fun p => max (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 p.1 p.2.1 p.2.2.1 p.2.2.2) (wittSubspaceDef_554 p.1),
    Primrec.nat_max.to_comp.comp
      (combinatorics_graph_prop_of_computable_lem_4 h_computable_hyp_4 c₃ h_computable_hyp_34 h_le_hyp_1694 h_computable_hyp_12 h_computable_hyp_48 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_eq_lem_520.comp Computable.fst),
    core_arithmetic_eq_lem_17362 hH hG hE h1 h3 he hcb hdm hdu hw h7 h_mvpoly_poly_hyp_12 hn hs hp hF⟩

theorem core_arithmetic_prop_of_computable_lem_2
    (h_computable_hyp_4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_34 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h_le_hyp_1694 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (h_computable_hyp_48 : Computable h_step_hyp_44312)
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136) (hG : IsWittSubspaceEqPred1560) (hE : IsWittSubspaceEqPred586)
    (h1 : IsInfPlaceFinPlaceExistsPred) (h3 : IsInfPlaceFinPlaceFinrankLePred14 C₃) (he : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hcb :
        MatrixStruct78) (hdm : MatrixDetProdStruct10)
    (hdu : MatrixDetProdStruct6) (hw : LinIndepCardStruct2) (h7 : IsInfPlaceFinPlaceFinrankLePred C₇) (hp :
        IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312)
    (hsub : IsSubmoduleEqPred32) : IsComputableExistsPred38 :=
  ⟨fun p => kappa39 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ h_step_hyp_44312 p.1 p.2.1 p.2.2,
    combinatorics_graph_prop_of_computable_lem_4 (Cₛ := fun _ _ _ => 0) h_computable_hyp_4 c₃ h_computable_hyp_34 h_le_hyp_1694 (Computable.const 0) h_computable_hyp_48 Computable.fst
      (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    core_arithmetic_prop_lem_1724 hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end ExplicitBounds.WittSubspaceNs696
