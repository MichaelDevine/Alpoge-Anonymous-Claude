import Proofs.ArtinGalois.PairBirational

namespace Arithmetic2.CoreArithmeticNs3662.Pair

theorem polynomial_rings_eq_lem_56 (h1 : IsArtinGaloisEqPred490) (h2 : PolynomialRingsBoundsNs4) (h3 : AbelianHeightsNs546) (h4 : IsArtinGaloisEqPred1244) (h5 : IsArtinGaloisEqPred710) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred564)
    (h7 : IsArtinGaloisEqPred550) (h_dvd_hyp_98 : ArtinGaloisNs2582) (h_eq_hyp_32 : IsArtinGaloisEqPred1692) (h_step_hyp_48100 : IsArtinGaloisEqPred478) (g : IsArtinGaloisEqPred652) (h12 : IsArtinGaloisEqPred1858) (h13 : IsArtinGaloisEqPred1278)
    (h_step_hyp_27294 : IsArtinGaloisEqPred1234) (h_norm_lt_hyp_10 : IsArtinGaloisEqPred992) (h_norm_lt_hyp_22 : IsArtinGaloisEqPred602) (h_le_hyp_4630 : IsArtinGaloisEqPred418) (h_step_hyp_41014 : IsArtinGaloisEqPred162) (h_eq_hyp_1574 : IsArtinGaloisEqPred72)
    (h_le_hyp_11598 : IsArtinGaloisEqPred580) (c : LinearRecurrenceNs64) (a : DegStruct10) (b : IsLinIndepSubmoduleExistsPred6) (p : MatrixLinearStruct8) (s : Positivity) (n : Count2) : Core :=
  have pl := h_norm_lt_hyp_10 a g (h_step_hyp_27294 a)
  have logSuppCoeffDef := h_norm_lt_hyp_22 a (h12 c a) (h13 a) (h_step_hyp_27294 a) pl
  h_le_hyp_11598 c a b s n (h_eq_hyp_32 c (h3 c (h2 c (h1 c))) (h4 c) (h_dvd_hyp_98 c (h5 c) (core_arithmetic_eq_lem_23628 c) (h7 c))) (h_step_hyp_48100 c) (h12 c a) (h13 a) (h_step_hyp_27294 a) logSuppCoeffDef
    (h_le_hyp_4630 a g (h12 c a) (h13 a) (h_step_hyp_27294 a) pl logSuppCoeffDef) (h_step_hyp_41014 c p) (h_eq_hyp_1574 c a b g (h13 a) (h_step_hyp_27294 a) pl logSuppCoeffDef)

end Arithmetic2.CoreArithmeticNs3662.Pair
