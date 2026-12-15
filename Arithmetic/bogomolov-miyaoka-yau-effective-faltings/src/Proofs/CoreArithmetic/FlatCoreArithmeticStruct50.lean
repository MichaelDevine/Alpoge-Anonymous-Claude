import Proofs.WittSubspace.FlatExt
import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum
import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

namespace Arithmetic2.Flat
open Arithmetic2.AllDegreesForm

structure CoreArithmeticStruct50 : Prop where
  ring : AbelianHeightsStruct108
  val_fld_412 : IdealStruct50
  conductor : MvpolyPolySurjStruct2
  sumDef_50 : IsPolynomialRingsEqPred1156
  element : IsWittSubspaceEqPred210
  arch : WittSubspaceNs96
  place : AbelianHeightsNs172
  derivAbsDef_16 : IsWittSubspaceEqPred778
  val_fld_2136 : IsWittSubspaceEqPred158
  values : WittSubspaceNs1026
  identity : ArtinGaloisNs2400
  IsPolynomialRingsExistsPred102 : ArtinGaloisNs432
  formula : WittSubspaceNs890

theorem core_arithmetic_prop_lem_1890 (h : CoreArithmeticStruct50) (hc : InfPlaceIdealNormIdealStruct10) (hb : InfPlaceIdealNormIdealStruct18) (hr : InfPlaceStruct2) :
    IsMvpolyPolyIdealLtPred2 :=
  h.formula (h.val_fld_2136 (h.element (h.sumDef_50 h.val_fld_412 h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.derivAbsDef_16 hc)) h.identity h.IsPolynomialRingsExistsPred102

namespace CoreArithmeticNs6
structure WittSubspaceNs1034 : Prop where
  two : SchemesCurvesNs710
  loc : IsPolynomialRingsEqPred134
  second : WittSubspaceNs846
  det_eq_lem_278 : WittSubspaceCharPNs2
  matrixLinearDef_288 : MatrixLinearNs882
  mono : WittSubspaceNs590
  step : AbelianHeightsNs58
  forms : WittSubspaceNs872
  base : IsCoreArithmeticEqPred2348
  choice : CoreArithmeticNs3694
  finrank_lt_lem_48 : IsWittSubspaceEqPred338
  finite : WittSubspaceNs1198
  infinite : IsWittSubspaceEqPred1126
  sums : WittSubspaceNs128
  cover : WittSubspaceNs382
  slope : PolynomialRingsNs306

theorem core_arithmetic_eq_lem_23632 (h : CoreArithmeticStruct50) (s : WittSubspaceNs1034) (hc : InfPlaceIdealNormIdealStruct10) (hb : InfPlaceIdealNormIdealStruct18) (hr : InfPlaceStruct2)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → FinrankLogCardStruct2 E 2 a (B a)) :
    SlopeTwoWith (wittSubspaceDef_248 fun a => wittSubspaceDef_1022 (B (5 * a ^ 2))) E :=
  have loc := s.loc h.val_fld_412
  s.slope h.IsPolynomialRingsExistsPred102 (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.finrank_lt_lem_48 hc)) (s.infinite h.ring s.two loc hb) s.sums
      s.forms (s.step s.second) s.mono)
    (s.matrixLinearDef_288 s.second (s.det_eq_lem_278 s.second)) E _ hE fun a ha =>
      core_arithmetic_prop_lem_1890 h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end CoreArithmeticNs6

end Arithmetic2.Flat
