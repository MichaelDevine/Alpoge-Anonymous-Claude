import Proofs.AbelianHeights.CTotDegExists

noncomputable section

open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B

namespace ProjectiveVarieties.C

def IsPolynomialRingsEqPred1604 : Prop := IsPolynomialRingsEqPred1216 fun Γ _ _ _ _ G => ∀ n d m e, PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ d → PolynomialRingsNs1072 Γ m → PolynomialRingsNs1072 Γ e →
  (PolynomialRingsNs1076 Γ fun z => IsTotDegExistsPred2 (e z) (G z)) ∧ PolynomialRingsNs1076 Γ fun z => IsDerivSumExistsPred2 (n z) (d z) (m z) (e z) (G z)

def IsPolynomialRingsEqPred1462 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PolynomialRingsNs1072 Γ E →
  PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ p → IsPolynomialRingsEqPred490 Γ y → IsPolynomialRingsEqPred490 Γ τ → PolynomialRingsNs1076 Γ fun a => IsSumExistsPred32 (E a) (b a) (y a) (τ a)

def IsPolynomialRingsEqPred896 : Prop := ComplexAnalyticNs36 fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), PolynomialRingsNs1072 Γ p → IsPolynomialRingsEqPred490 Γ τ →
  PolynomialRingsNs1076 Γ fun z => IsAbsExistsPred196 (D z).n (k z) (D z).G (D z).y (τ z)

structure PolynomialRingsStruct340 : Prop extends PolynomialRingsStruct298, PolynomialRingsStruct458 where
  val_fld_3912 : IsIdealExistsPred16
  conductor : PolynomialRingsNs22
  polynomial_rings_iff_of_mvpoly_poly_lem_10 : IsArtinGaloisIffPred110
  val_fld_4548 : IsArtinGaloisIffPred102
  val_fld_5150 : IsArtinGaloisLePred66
  val_fld_1962 : IsDiscrFinrankMatrixExistsPred6
  val_fld_1016 : IdealDiscrFinrankStruct
  val_fld_3220 : IsComputableMonoExistsPred
  val_fld_438 : IsLogHeightFinrankSumLePred2
  val_fld_6150 : IsPolynomialRingsMemPred24
  val_fld_4734 : IsAbelianHeightsExistsPred240
  val_fld_1260 : IsPrimeExistsPred184
  ideal_det_eq_lem_2 : ArtinGaloisNs490
  val_fld_596 : IsPrimeSpectrumIdealCardMemPred
  polynomial_rings_eq_lem_3916 : MvpolyPolyCoeffStruct
  val_fld_4908 : IsArtinGaloisLtPred80
  traceDual : SmoothHypersurfaces.WittSubspaceNs276
  hull : SmoothHypersurfaces.WittSubspaceNs20
  level : UniformPoints2.GeneralPosition.Bounded2
  maps : UniformPoints2.GeneralPosition.PolynomialRingsNs4

structure PolynomialRingsStruct114 : Prop extends PolynomialRingsStruct382 where
  val_fld_2000 : IsMvpolyPolyCoeffEqZeroPred
  val_fld_536 : IsMvpolyPolyEqPred120
  val_fld_1594 : IsPolynomialRingsEqPred96

structure PolynomialRingsStruct406 : Prop where
  gauge : PolynomialRingsStruct340 → IsSubadditiveTensorNorm
  val_fld_2602 : PolynomialRingsStruct340 → IsSubadditiveTensorNorm → IsAbelianHeightsLtPred36
  coreArithmeticDef_2010 : PolynomialRingsStruct340 → IsAbelianHeightsExistsPred140
  val_fld_24 : PolynomialRingsStruct340 → IsSubadditiveTensorNorm → IsAbelianHeightsExistsPred140 → IsAbelianHeightsLePred102
  val_fld_5734 : PolynomialRingsStruct340 → IsPrimeIffPred8
  val_fld_3466 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1604
  val_fld_1688 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1462
  val_fld_1108 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred896
  val_fld_3518 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1604 → IsPolynomialRingsEqPred1462 → IsPolynomialRingsEqPred896 → IsPolynomialRingsEqPred178 IsAbelianHeightsExistsPred282
  val_fld_292 : PolynomialRingsStruct340 → ValAbsSumStruct → ValAbsStruct12
  val_fld_5806 : PolynomialRingsStruct340 → AbelianHeightsStruct90
  val_fld_2142 : PolynomialRingsStruct340 → IsSumNeZeroPred14
  val_fld_6530 : PolynomialRingsStruct340 → IsAbelianHeightsEventuallyPred
  val_fld_4020 : PolynomialRingsStruct340 → IsLogHeightFinrankLePred6
  val_fld_1904 : PolynomialRingsStruct340 → IsAbelianHeightsExistsPred66
  val_fld_2716 : PolynomialRingsStruct340 → IsPolynomialRingsExistsPred294 → IsAbelianHeightsLtPred36 → IsPrimeIffPred8 → ValAbsStruct12 → AbelianHeightsStruct90 → IsAbelianHeightsEventuallyPred → IsAbelianHeightsExistsPred66 → E.CompleteVarieties IsAbelianHeightsExistsPred282
  val_fld_4570 : PolynomialRingsStruct340 → IsAbelianHeightsLePred102 → IsPrimeIffPred8 → AbelianHeightsStruct90 → IsLogHeightDiscrFinrankExistsPred20 → IsLogHeightFinrankLePred6 → IsAbelianHeightsExistsPred66 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred282 → IsDiscrFinrankLogLePred4
  val_fld_6196 : PolynomialRingsStruct340 → IsPrimeSpectrumIdealNormIdealExistsPred24
  val_fld_1464 : PolynomialRingsStruct340 → IsDiscrFinrankLogLePred4 → IsPrimeSpectrumIdealNormIdealExistsPred24 → IsIdealEqPred4
  val_fld_2320 : PolynomialRingsStruct340 → IsIdealEqPred4 → IsIdealExpCardExistsPred
  val_fld_386 : PolynomialRingsStruct340 → IsIdealCardLePred
  val_fld_4434 : PolynomialRingsStruct340 → IsDiscrFinrankCardExistsPred
  val_fld_3454 : PolynomialRingsStruct340 → CardStruct68
  effective : PolynomialRingsStruct340 → IsIdealEqPred4 → IsIdealExpCardExistsPred → IsIdealCardLePred → IsDiscrFinrankCardExistsPred → CardStruct68 → AbelianHeightsNs558.PolynomialRingsNs966
  inst : PolynomialRingsStruct340 → AbelianHeightsNs558.IsMvpolyPolyIdealLtPred

theorem core_arithmetic_eq_lem_15276 (o : PolynomialRingsStruct340) (f : PolynomialRingsStruct114) (q : PolynomialRingsStruct406) (polynomial_rings_eq_lem_2330 : E.ArtinGaloisNs50) (h_step_hyp_12060 : IsPolynomialRingsExistsPred294) (h_step_hyp_2744 : ValAbsSumStruct)
    (h_step_hyp_54652 : IsLogHeightDiscrFinrankExistsPred20) : AbelianHeightsNs558.PolynomialRingsNs966 :=
  have h_eq_hyp_7410 := q.gauge o
  have h_eq_hyp_6670 := q.val_fld_2602 o h_eq_hyp_7410
  have h_eq_hyp_8848 := q.coreArithmeticDef_2010 o
  have h_eq_hyp_1028 := q.val_fld_24 o h_eq_hyp_7410 h_eq_hyp_8848
  have h_eq_hyp_9232 := q.val_fld_5734 o
  have h_eq_hyp_5460 := q.val_fld_3466 f
  have h_eq_hyp_4824 := q.val_fld_1688 f
  have h_eq_hyp_928 := q.val_fld_1108 f
  have h_eq_hyp_7194 := q.val_fld_3518 f h_eq_hyp_5460 h_eq_hyp_4824 h_eq_hyp_928
  have h_eq_hyp_4900 := q.val_fld_292 o h_step_hyp_2744
  have h_eq_hyp_2104 := q.val_fld_5806 o
  have h_eq_hyp_9332 := q.val_fld_6530 o
  have h_eq_hyp_326 := q.val_fld_4020 o
  have h_eq_hyp_5476 := q.val_fld_1904 o
  have h_eq_hyp_9262 := q.val_fld_2716 o h_step_hyp_12060 h_eq_hyp_6670 h_eq_hyp_9232 h_eq_hyp_4900 h_eq_hyp_2104 h_eq_hyp_9332 h_eq_hyp_5476
  have h_eq_hyp_4104 := polynomial_rings_eq_lem_2330 _ h_eq_hyp_7194 h_eq_hyp_9262
  have h_eq_hyp_6260 := q.val_fld_4570 o h_eq_hyp_1028 h_eq_hyp_9232 h_eq_hyp_2104 h_step_hyp_54652 h_eq_hyp_326 h_eq_hyp_5476 h_eq_hyp_4104
  have h_eq_hyp_366 := q.val_fld_6196 o
  have h_eq_hyp_4778 := q.val_fld_1464 o h_eq_hyp_6260 h_eq_hyp_366
  have h_eq_hyp_2460 := q.val_fld_2320 o h_eq_hyp_4778
  have h_eq_hyp_4144 := q.val_fld_386 o
  have h_eq_hyp_4902 := q.val_fld_4434 o
  have h_eq_hyp_2074 := q.val_fld_3454 o
  have h_eq_hyp_3006 := q.effective o h_eq_hyp_4778 h_eq_hyp_2460 h_eq_hyp_4144 h_eq_hyp_4902 h_eq_hyp_2074
  h_eq_hyp_3006

end ProjectiveVarieties.C
