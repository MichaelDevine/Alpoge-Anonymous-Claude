module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_2410 (h_step_hyp_37732 : MatrixLinearNs2574) (submodule_le_lem_172 : IsMvpolyPolyIdealExistsPred96)
    (hsep : IdealPrimeStruct56) (witt_subspace_eq_zero_lem_174 : IsMvpolyPolyIdealExistsPred4)
    (h_supp_mem_hyp_54 : SumStruct82) (hdom : PolyInjNatDegStruct)
    (h_step_hyp_22504 : IsArtinGaloisEqPred132) (matrixLinearDef_1242 : MvpolyPolyTotDegStruct46)
    (h_step_hyp_30070 : MvpolyPolyDegStruct2) (h_exists_hyp_278 : IsArtinGaloisEqPred1642)
    (h_eq_hyp_6184 : IsArtinGaloisEqPred1050) (h_exp_eq_hyp_4 : IsArtinGaloisEqPred1554)
    (hcomplete : IsArtinGaloisEqPred126) : IsPolynomialRingsExistsPred168 :=
  hcomplete h_step_hyp_37732 submodule_le_lem_172
    (h_exp_eq_hyp_4 h_step_hyp_37732 submodule_le_lem_172 (h_eq_hyp_6184 hsep witt_subspace_eq_zero_lem_174 (h_step_hyp_22504 h_supp_mem_hyp_54 hdom) (h_exists_hyp_278 matrixLinearDef_1242 h_step_hyp_30070)))

end Arithmetic2.AbelianHeights
