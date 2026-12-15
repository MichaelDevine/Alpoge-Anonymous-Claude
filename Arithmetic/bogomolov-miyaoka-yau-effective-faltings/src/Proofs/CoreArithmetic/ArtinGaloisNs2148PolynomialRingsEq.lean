import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

theorem polynomial_rings_eq_lem_56 (d : IsPolynomialRingsEqPred1104) (h2 : WittSubspaceNs318) (a1 : IsPolynomialRingsEqPred22) (a2 : IsPolynomialRingsEqPred1094) (a3 : IsPolynomialRingsEqPred1268) (polynomial_rings_le_lem_1128 : IsPolynomialRingsEqPred1298)
    (h4 : IsPolynomialRingsEqPred260) (h5 : IsPolynomialRingsEqPred210)
    (core_arithmetic_eq_lem_23628 : IsWittSubspaceEqPred40) (h7 : IsPolynomialRingsEqPred1346) (h_dvd_hyp_98 : IsPolynomialRingsEqPred374) (h_eq_hyp_32 : CombinatoricsGraphNs226) (h_step_hyp_48100 : IsPolynomialRingsEqPred208) (h_step_hyp_13094 : IsPolynomialRingsEqPred806) (h12 : IsPolynomialRingsEqPred684)
    (h13 : IsPolynomialRingsEqPred996) (h_step_hyp_27294 : IsPolynomialRingsEqPred1366) (h_norm_lt_hyp_10 : IsPolynomialRingsEqPred1532) (s : IsPolynomialRingsEqPred1034) (h_le_hyp_4630 : IsPolynomialRingsEqPred914) (h_step_hyp_41014 : IsPolynomialRingsEqPred978)
    (h_eq_hyp_1574 : IsPolynomialRingsEqPred1460) (h_le_hyp_11598 : IsSchemeEqPred16) (h21 : IsPolynomialRingsEqPred1528) (h_step_hyp_13280 : IsPolynomialRingsEqPred158) (h23 : IsPolynomialRingsEqPred1224)
    (h_le_hyp_12202 : IsPolynomialRingsEqPred220) (h_le_hyp_6742 : IsPolynomialRingsEqPred580) (h_step_hyp_31432 : IsPolynomialRingsEqPred832) (h_eq_hyp_3496 : IsPolynomialRingsEqPred230) (c : LinearRecurrenceNs64)
    (p : MatrixLinearStruct8) : (Core → ConvexMeasureNs48) ∧ ArtinGaloisStruct64 ∧ IsArtinGaloisExistsPred244 :=
  have e : IsPolynomialRingsEqPred920 := ⟨a1 c, a2 c (a1 c), a3 c (a1 c) (a2 c (a1 c)), polynomial_rings_le_lem_1128 c d (a1 c)⟩
  ⟨fun k => h_norm_lt_hyp_10 c p k (h2 c) e (h4 c e) (h7 e) (h_eq_hyp_32 c h_dvd_hyp_98) (h_step_hyp_48100 d) (h_step_hyp_13094 c p) (h12 c p) (h13 (h5 c d e) (core_arithmetic_eq_lem_23628 c))
      (h_step_hyp_27294 c (core_arithmetic_eq_lem_23628 c)), h_le_hyp_4630 c p d (core_arithmetic_eq_lem_23628 c) (h7 e) (h_eq_hyp_32 c h_dvd_hyp_98) s,
    h_eq_hyp_3496 (h5 c d e) (h_le_hyp_12202 c p d (h_step_hyp_13094 c p) (h23 c p d (h_step_hyp_13280 h_step_hyp_41014 h_eq_hyp_1574 (h_le_hyp_11598 c) (h21 c) s))) (h_le_hyp_6742 c p d e (h_step_hyp_13094 c p)) (h_step_hyp_31432 c)⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
