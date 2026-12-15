import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

namespace Arithmetic2.ArtinGaloisNs1284
open Arithmetic2.ArtinGaloisNs304

def IsCoreArithmeticEqPred2944 : Prop := Choice → IsWittSubspaceLePred176 → IsWittSubspaceNeZeroPred48 → IsWittSubspaceIffPred4 → IsArtinGaloisExistsPred340 → ArtinGaloisDegreeNs → IsCoreArithmeticExistsPred20 → ArtinGaloisStruct442 → ConvexMeasureNs8

theorem core_arithmetic_prop_lem_3162 (r : MatrixLinearNs100) (c : IsArtinGaloisEqPred618) (t : IsWittSubspaceEqPred772) (h1 : CoreArithmeticNs228 IsArtinGaloisEqPred1328) (h2 : CoreArithmeticNs228 IsArtinGaloisLePred146) (h3 : IsWittSubspaceLePred176)
    (h4 : IsWittSubspaceNeZeroPred48) (h5 : IsWittSubspaceIffPred4) (core_arithmetic_eq_lem_23628 : CoreArithmeticNs228 IdealPrimeStruct48) (h7 : CoreArithmeticNs228 IsArtinGaloisEqPred942) (h_dvd_hyp_98 : CoreArithmeticNs228 IsArtinGaloisEqZeroPred2) (h_eq_hyp_32 : CoreArithmeticNs228 IsArtinGaloisLePred188)
    (h_step_hyp_48100 : CoreArithmeticNs228 ArtinGaloisDegreeNs) (h_norm_lt_hyp_10 : IsCoreArithmeticExistsPred20) (h_step_hyp_13094 : CoreArithmeticNs228 ArtinGaloisStruct442) (h_step_hyp_27294 : CoreArithmeticNs228 CoreArithmeticNs62) (g1 : IsArtinGaloisEqPred1846) (g2 : IsWittSubspaceEqPred1130)
    (coreArithmeticDef_2204 : IsCoreArithmeticEqPred2944) (artin_galois_eq_lem_10278 : MatrixLinearNs758) (artin_galois_eq_lem_4184 : IsCoreArithmeticEqPred126) : Local2 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  artin_galois_eq_lem_4184 artin_galois_eq_lem_10278 (g2 c t h3 h4 h5 e (core_arithmetic_eq_lem_23628 r c t) (h7 r c t) (h_dvd_hyp_98 r c t) (h_eq_hyp_32 r c t))
    (coreArithmeticDef_2204 c h3 h4 h5 e (h_step_hyp_48100 r c t) h_norm_lt_hyp_10 (h_step_hyp_13094 r c t)) (h_step_hyp_27294 r c t)

end Arithmetic2.ArtinGaloisNs1284
