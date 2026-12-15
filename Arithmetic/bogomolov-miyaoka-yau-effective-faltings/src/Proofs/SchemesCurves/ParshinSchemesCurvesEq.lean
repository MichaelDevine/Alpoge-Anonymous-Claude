import Proofs.CoreArithmetic.ArtinGaloisNs52Done
import Proofs.CoreArithmetic.MatrixLinearNs1896Done
import Proofs.CoreArithmetic.LocDone
import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart8
import Proofs.CoreArithmetic.Data2Done
import Proofs.CoreArithmetic.WittSubspaceNs2AbsExistsPred108
import Proofs.CoreArithmetic.ValWittSubspaceEq
import Proofs.CoreArithmetic.WittSubspaceLawsNs2Done
import Proofs.CoreArithmetic.WittSubspaceNs958MatrixLinear1292
import Proofs.CoreArithmetic.InterDone
import Proofs.CoreArithmetic.CoreArithmeticNs12Done
import Proofs.CoreArithmetic.ConvexMeasureNs34Done
import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart5
import Proofs.CoreArithmetic.WittSubspaceNs2MatrixLinearMatrix
import Proofs.CoreArithmetic.CombinatoricsGraphNsCoreArithmeticEq
import Proofs.CoreArithmetic.WittSubspaceNs2PrimeAbsEq
import Proofs.SchemesCurves.SchemeCoreArithmeticNs2976
import Proofs.CoreArithmetic.ArtinGaloisNs2Done
import Proofs.CoreArithmetic.CoreArithmeticNs48WittSubspaceEq
import Proofs.CoreArithmetic.LinearRecurrenceNs8WittSubspaceEq
import Proofs.CoreArithmetic.ParshinCoreArithmeticNs184

namespace Arithmetic2.Parshin

open WittSubspaceNs2 WittSubspaceNs958

theorem schemes_curves_eq_lem_1644 : CoreArithmeticNs184 :=
  ⟨CombinatoricsGraphNs.core_arithmetic_eq_lem_14532, CoreArithmeticNs12.done, Inter.done, MatrixLinearNs1896.done, ArtinGaloisNs2.done, Val.witt_subspace_eq_of_mvpoly_poly_lem_350, Loc.done⟩

theorem schemes_curves_eq_lem_2550 : CoreArithmeticStruct332 :=
  ⟨prime_abs_eq_lem, core_arithmetic_eq_lem_8514, fun c p v m => core_arithmetic_eq_lem_19216 c p v v.matrix_linear_ne_of_mvpoly_poly_lem m.pole, matrix_linear_prop_of_matrix_lem, LinearRecurrenceNs8.witt_subspace_eq_of_mvpoly_poly_lem_350, CoreArithmeticNs48.witt_subspace_eq_of_mvpoly_poly_lem_350, Data2.done, IsAbsExistsPred108⟩

theorem schemes_curves_eq_lem_3954 : IsArtinGaloisExistsPred288 ∧ IsSubmoduleExistsPred50 ∧ IsSumLePred102 :=
  ⟨Inter.done matrix_linear_eq_lem_7804 (CoreArithmeticNs12.done matrix_linear_eq_lem_7804), MatrixLinearNs1896.done matrix_linear_eq_lem_7804 CombinatoricsGraphNs.core_arithmetic_eq_lem_14532⟩

theorem core_arithmetic_prop_lem_2122 (s : MatrixLinearNs1334.LinIndepProdStruct) : PolynomialRingsNs368 := schemes_curves_eq_lem_1644.core_arithmetic_eq_lem_936 matrix_linear_eq_lem_7804 s

theorem scheme_eq_lem_128 (s : MatrixLinearNs1334.LinIndepProdStruct) (d : IsDerivSumExistsPred4) : IsAbelianHeightsExistsPred270 ∧ IsFinPlaceFinrankExistsPred16 :=
  log_card_sum_le_lem schemes_curves_eq_lem_1644 schemes_curves_eq_lem_2550 matrix_linear_eq_lem_7804 (CoreArithmeticNs3662.Variants.done CoreArithmeticNs3662.disjointDef).2.2.1
    (ArtinGaloisNs214.ArtinGaloisNs52.done matrix_linear_eq_lem_7804.val_fld_1726 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem matrix_linear_eq_lem_7804.val_fld_880) s d

theorem core_arithmetic_eq_lem_136 (k : Scheme.SchemesCurvesStruct36) (w : SmoothCurve.SchemesCurvesStruct40) : WittSubspaceLawsNs2.PolynomialRingsStruct232 :=
  have v := schemes_curves_eq_lem_1644.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_eq_lem_7804
  have c := schemes_curves_eq_lem_2550.val_fld_4736 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem prime_abs_eq_lem v (core_arithmetic_eq_lem_8514 prime_abs_eq_lem)
  have p := Scheme.core_arithmetic_eq_lem_304 k matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  ⟨matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem, v, Val.combinatorics_graph_eq_lem_2020 Val.core_arithmetic_le_lem_4840, prime_abs_eq_lem, c, CombinatoricsGraphNs554 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem c.eq, ArtinGaloisNs1750 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem prime_abs_eq_lem, k, w,
    p.val_fld_6100, p.val_fld_3984, p.galois_finrank_exists_lem_2, p.val_fld_5086, p.val_fld_4454, p.val_fld_5466, p.val_fld_6662, p.val_fld_5400, p.tower, p.artin_galois_iff_of_mvpoly_poly_lem_72,
    p.val_fld_5884, p.scheme_eq_lem_232⟩

theorem matrix_linear_ne_zero_lem_578 (k : Scheme.SchemesCurvesStruct36) (w : SmoothCurve.SchemesCurvesStruct40) : AbelianHeightsStruct180 := (WittSubspaceLawsNs2.done (core_arithmetic_eq_lem_136 k w)).1

theorem matrix_linear_prop_lem_2180 (k : Scheme.SchemesCurvesStruct36) (w : SmoothCurve.SchemesCurvesStruct40) (p : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g)
    (s : MatrixLinearNs1334.LinIndepProdStruct) (d : IsDerivSumExistsPred4) : IsPrimeSpectrumFinrankLogExistsPred ∧ IsPrimeSpectrumIdealNormIdealExistsPred4 :=
  ⟨Scheme.done k matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem p (scheme_eq_lem_128 s d).1, (WittSubspaceLawsNs2.done (core_arithmetic_eq_lem_136 k w)).2 p (scheme_eq_lem_128 s d).2⟩

end Arithmetic2.Parshin
