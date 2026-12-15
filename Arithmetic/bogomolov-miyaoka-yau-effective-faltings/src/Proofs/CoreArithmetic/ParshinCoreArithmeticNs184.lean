import Proofs.CoreArithmetic.MatrixLinearNs1896PolynomialRingsEq
import Proofs.CoreArithmetic.LocPolynomialRingsEq
import Proofs.CoreArithmetic.LocCoreArithmeticEqPart20
import Proofs.CoreArithmetic.Data2PolynomialRingsEq
import Proofs.CoreArithmetic.WittSubspaceNs2PolynomialRingsEq
import Proofs.SchemesCurves.WittSubspaceLawsNs2PolynomialRingsStruct232
import Proofs.CoreArithmetic.InterPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticEq

namespace Arithmetic2.Parshin

open CoreArithmeticNs3662 WittSubspaceNs2

structure CoreArithmeticNs184 : Prop where
  core_arithmetic_eq_lem_14532 : MatrixLinearStruct324
  line : ArtinGaloisNs206 → MatrixLinearStruct228
  inter : ArtinGaloisNs206 → MatrixLinearStruct228 → IsArtinGaloisExistsPred288
  val_fld_2878 : ArtinGaloisNs206 → MatrixLinearStruct324 → IsSubmoduleExistsPred50 ∧ IsSumLePred102
  sheaf : ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs1334.LinIndepProdStruct → IsArtinGaloisExistsPred288 → IsSubmoduleExistsPred50 → IsSumLePred102 → PolynomialRingsNs368
  val : LinearRecurrenceNs64 → MatrixLinearStruct8 → ArtinGaloisNs3152.ArtinGaloisStruct454 → ArtinGaloisNs3152.ArtinGaloisStruct266 → Val.CoreArithmeticNs134
  cert : Loc.PolynomialRingsNs54 → Local2

structure CoreArithmeticStruct332 : Prop where
  place : WittSubspaceNs188
  val_fld_6754 : WittSubspaceNs188 → WittSubspaceStruct314
  val_fld_4736 : LinearRecurrenceNs64 → WittSubspaceNs188 → Val.CoreArithmeticNs134 → WittSubspaceStruct314 → MatrixLinearStruct278
  core : LinearRecurrenceNs64 → WittSubspaceNs188 → WittSubspaceStruct314 → MatrixLinearStruct278 → WittSubspaceNs2.Core
  term : DegStruct10 → ArtinGaloisNs3152.ArtinGaloisStruct454 → Val.CoreArithmeticNs134 → WittSubspaceNs188 → ArtinGaloisNs214.Dual → LinearRecurrenceNs8.CoreArithmeticNs134
  MatrixLinearNs2798 : LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct266 → Val.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134
  data : ArtinGaloisNs206 → IsCoreArithmeticEqPred2592 → Val.CoreArithmeticNs134 → WittSubspaceNs188 → LinearRecurrenceNs8.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134 → Local2 → PolynomialRingsNs368 → SchemesCurvesGaloisNs ∧ IsMvpolyPolyExistsPred216
  IsAbsExistsPred108 : WittSubspaceNs188 → WittSubspaceStruct314 → WittSubspaceNs2.IsContMatrixAbsExistsPred2 → WittSubspaceNs2.Core → IsDerivSumExistsPred4 →
    (SchemesCurvesGaloisNs → IsAbelianHeightsExistsPred270) ∧ (IsMvpolyPolyExistsPred216 → IsFinPlaceFinrankExistsPred16)

theorem CoreArithmeticNs184.witt_subspace_eq_of_mvpoly_poly_lem_350 (g : CoreArithmeticNs184) (k : ArtinGaloisNs206) : Val.CoreArithmeticNs134 := g.val k.polynomial_rings_mem_of_has_deriv_deriv_lem k.pairing k.val_fld_880 k.val_fld_4818

theorem CoreArithmeticNs184.core_arithmetic_eq_lem_936 (g : CoreArithmeticNs184) (k : ArtinGaloisNs206) (s : MatrixLinearNs1334.LinIndepProdStruct) : PolynomialRingsNs368 :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.val_fld_2878 k g.core_arithmetic_eq_lem_14532).1 (g.val_fld_2878 k g.core_arithmetic_eq_lem_14532).2

theorem log_card_sum_le_lem (g : CoreArithmeticNs184) (a : CoreArithmeticStruct332) (k : ArtinGaloisNs206) (n : IsCoreArithmeticEqPred2592) (u : ArtinGaloisNs214.Dual) (s : MatrixLinearNs1334.LinIndepProdStruct)
    (d : IsDerivSumExistsPred4) : IsAbelianHeightsExistsPred270 ∧ IsFinPlaceFinrankExistsPred16 :=
  have v := g.witt_subspace_eq_of_mvpoly_poly_lem_350 k
  have m := a.val_fld_6754 a.place
  have c := a.val_fld_4736 k.polynomial_rings_mem_of_has_deriv_deriv_lem a.place v m
  have r := a.data k n v a.place (a.term k.val_fld_1726 k.val_fld_880 v a.place u) (a.MatrixLinearNs2798 k.polynomial_rings_mem_of_has_deriv_deriv_lem k.val_fld_4818 v)
    (g.cert (Loc.core_arithmetic_eq_lem_14920 k (g.line k) v)) (g.core_arithmetic_eq_lem_936 k s)
  have e := a.IsAbsExistsPred108 a.place m c.form (a.core k.polynomial_rings_mem_of_has_deriv_deriv_lem a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end Arithmetic2.Parshin
