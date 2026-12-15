import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

namespace Arithmetic2.Parshin.WittSubspaceNs2

theorem core_arithmetic_prop_lem_2144 (h1 : IsMatrixLinearEqPred1898) (h2 : ArtinGaloisNs500) (h3 : CoreArithmeticNs2916) (h4 : IsCoreArithmeticEqPred2368) (h5 : IsMatrixLinearEqPred958) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred356)
    (h7 : IsMatrixLinearEqPred338) (h_dvd_hyp_98 : IsMatrixLinearEqPred1988) (h_eq_hyp_32 : IsCoreArithmeticEqPred1446) (h_step_hyp_48100 : IsMatrixLinearEqPred1736) (h_step_hyp_13094 : IsCoreArithmeticEqPred1466) (h12 : IsMatrixLinearEqPred564)
    (h13 : IsMatrixLinearEqPred1798) (h_step_hyp_27294 : IsMatrixLinearEqPred820) (h_norm_lt_hyp_10 : CoreArithmeticNs1280) (h_norm_lt_hyp_22 : IsMatrixLinearEqPred808) (h_le_hyp_4630 : IsMatrixLinearEqPred358) (h_step_hyp_41014 : IsMatrixLinearEqPred522)
    (h_eq_hyp_1574 : CoreArithmeticNs3712) (h_le_hyp_11598 : IsMatrixLinearEqPred466) (h21 : IsMatrixLinearEqPred1006) (c : CoreArithmeticNs3662.LinearRecurrenceNs64) (p : WittSubspaceNs188) (v : Val.CoreArithmeticNs134)
    (n : Val.FinrankSumStruct) (q : CoreArithmeticEchelonNs4) : MatrixLinearStruct278 :=
  ⟨h4 c, h5 (h1 c p) (h4 c), h7 c v n, h_eq_hyp_32 v (h4 c) core_arithmetic_eq_lem_23628 (h7 c v n) h_dvd_hyp_98, h_step_hyp_13094 v core_arithmetic_eq_lem_23628 (h7 c v n) (h_step_hyp_48100 v),
    h21 p v (h_eq_hyp_1574 v q (h3 p v (h2 v)) (h_le_hyp_4630 v (h4 c)) (h_step_hyp_41014 p (h1 c p)))
      (h_le_hyp_11598 v (h1 c p) (h4 c) (h_norm_lt_hyp_10 p (h4 c) (h_step_hyp_48100 v) (h12 v (h2 v)) (h13 v) (h_step_hyp_27294 v)) (h_norm_lt_hyp_22 v))⟩

end Arithmetic2.Parshin.WittSubspaceNs2
