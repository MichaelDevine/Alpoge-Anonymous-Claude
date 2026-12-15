import Proofs.CoreArithmetic.RelativeFormCoreArithmeticEqPart5
import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients
import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs14CoreArithmeticEq
import Proofs.CoreArithmetic.PolynomialRingsNs70AbsLe130
import Proofs.MatrixLinear.PolynomialRingsNs70MatrixLinearLe
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticLePart3
import Proofs.MatrixLinear.PolynomialRingsNs86PolyCoeffSumMem
import Proofs.PolynomialRings.PolynomialRingsNs86PolynomialRingsNs2098
import Proofs.MatrixLinear.PolynomialRingsNs86LinearLinIndepFinrank
import Proofs.MatrixLinear.PolynomialRingsNs86SubmoduleProd2
import Proofs.CoreArithmetic.PolynomialRingsNs86CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs86SuppCoeffLe
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart2
import Proofs.MatrixLinear.WittSubspaceNs66AbsLe572
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEq
import Proofs.SchemesCurves.MatrixLinearNs2526MvpolyPolyEq
import Proofs.ArtinGalois.MatrixLinearNs2526ArtinGalois394
import Proofs.CoreArithmetic.MatrixLinearNs2526LocalCoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs2526PolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs2526DerivExistsMvpoly
import Proofs.PolynomialRings.MatrixLinearNs2526FractionsPrime250
import Proofs.WittSubspace.WittSubspaceNs1084PrimeSpectrumFin
import Proofs.WittSubspace.WittSubspaceNs1084IdealNormIdeal
import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsEq
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticStruct286
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticLePart2
import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog
import Proofs.WittSubspace.WittSubspaceNs66QuotientsWittSubspaceMvpoly
import Proofs.AbelianHeights.WittSubspaceNs66AbelianHeightsLe
import Proofs.MatrixLinear.WittSubspaceNs66NormMvpolyPolySupp
import Proofs.WittSubspace.WittSubspaceNs66InfPlaceFin
import Proofs.PolynomialRings.WittSubspaceNs66WittSubspaceMvpoly
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs708SumLe1244
import Proofs.WittSubspace.ArtinGaloisNs60FinPlaceLog

namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.Variants Arithmetic2.Variants.PolynomialRingsNs2322 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612

structure CoreArithmeticStruct512 : Prop where
  traces : MatrixLinearNs2646
  deriv_sum_eq_of_analytic_lem : PolynomialRingsNs2264
  fields : PolynomialRingsNs1542
  next : IsWittSubspaceEqPred542
  val_fld_32 : AbelianHeightsNs422
  initial : MvpolyPolyMatrixStruct30
  step : IsWittSubspaceEqPred90
  val_fld_6622 : AbelianHeightsNs290
  wittSubspaceDef_534 : WittSubspaceNs732
  convexMeasureDef_208 : MvpolyPolyTotDegStruct24
  frames : AbelianHeightsNs200

structure CoreArithmeticNs2310 : Prop where
  quot : IsWittSubspaceEqPred1514
  gradient : IsMonoEqPred
  ideal_exists_of_mvpoly_poly_lem_16 : IsWittSubspaceEqPred68
  field : IsWittSubspaceEqPred402
  dual : IsWittSubspaceEqPred692
  sum_eq_lem_2612 : WittSubspaceNs90

open RelativeForm in
theorem core_arithmetic_eq_lem_6220 (a : ℕ) : RelativeForm.TotDegSumStruct a (artinGaloisDef_40 a 9) :=
  abelian_heights_eq_lem_2256 core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 (witt_subspace_eq_lem_3242 (witt_subspace_le_lem_254 matrix_linear_eq_lem_11342) (witt_subspace_eq_lem_3042 core_arithmetic_eq_lem_23668))
    (One.card_le_lem_790 CombinatoricsGraphNs30.abs_eq_lem_1488 One.polynomial_rings_eq_lem_7356 core_arithmetic_eq_lem_2700 core_arithmetic_eq_lem_23128 core_arithmetic_eq_lem_1178) a _ _
    (core_arithmetic_eq_lem_17012 (i := 7) core_arithmetic_eq_lem_16344)
    (core_arithmetic_eq_lem_6396 combinatorics_graph_eq_lem_6106 core_arithmetic_eq_lem_16344 a _ _ (core_arithmetic_eq_lem_17012 (i := 4) core_arithmetic_eq_lem_16344)
      (core_arithmetic_eq_lem_18778 (CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344) a MatrixLinearNs768.PolynomialRingsNs14.core_arithmetic_eq_lem_5062 ArtinGaloisNs3096.polynomial_rings_eq_lem_6494
        ArtinGaloisNs3096.polynomial_rings_eq_lem_5468 _ fun _ => le_rfl))
    (core_arithmetic_lt_lem_908
    ⟨core_arithmetic_eq_lem_332, core_arithmetic_eq_lem_5460, polynomial_rings_eq_lem_180, polynomial_rings_le_lem_304, polynomial_rings_eq_lem_1400, CoreArithmeticNs2976.core_arithmetic_eq_lem_22750, abs_le_lem_2054,
      witt_subspace_eq_lem_1936⟩ a _ fun _ => le_rfl)

theorem core_arithmetic_eq_lem_5504 : PolynomialRingsNs86.IsMvpolyPolyIdealEqZeroPred :=
  PolynomialRingsNs86.polynomial_rings_eq_lem_7446 PolynomialRingsNs86.matrix_linear_eq_lem_1614 PolynomialRingsNs86.abelianHeightsDef_650

theorem core_arithmetic_eq_lem_9552 (t : CoreArithmeticStruct512) : IsWittSubspaceEqPred1382 :=
  have s := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  have rank := PolynomialRingsNs86.matrix_linear_eq_lem_12290 core_arithmetic_eq_lem_5504
  t.frames core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 ArtinGaloisNs60.fin_place_eq_lem_34 s.height PolynomialRingsNs2322.PolynomialRingsNs70.det_ne_zero_lem_112 (t.wittSubspaceDef_534 MatrixLinearNs1664.TensorLiouvilleTellNs.combinatorics_graph_eq_zero_lem_638)
    t.convexMeasureDef_208 core_arithmetic_eq_lem_11880 fun a =>
    have absDef_402 := core_arithmetic_eq_lem_9750 a _ _ (core_arithmetic_eq_lem_17012 (i := 0) (j := 4) core_arithmetic_eq_lem_16344)
    have coreArithmeticDef_1626 := (core_arithmetic_eq_lem_17012 (a := a) (i := 9) (j := 10) core_arithmetic_eq_lem_16344).1
    t.val_fld_6622 core_arithmetic_eq_lem_16780 t.initial PolynomialRingsNs2322.PolynomialRingsNs70.core_arithmetic_lt_lem_870 a (artinGaloisDef_40 a 9) coreArithmeticDef_1626
      (t.step core_arithmetic_eq_lem_16780 a _ coreArithmeticDef_1626
        (t.fields core_arithmetic_eq_lem_16780 (PolynomialRingsNs86.polynomial_rings_eq_lem_4544 rank) (PolynomialRingsNs74.PolynomialRingsNs86.core_arithmetic_eq_lem_16750 rank)
          (t.traces (CoreArithmeticNs3150.witt_subspace_eq_lem_880 core_arithmetic_eq_lem_23668)) a _ _ (core_arithmetic_eq_lem_17012 (i := 4) core_arithmetic_eq_lem_16344)
          (t.deriv_sum_eq_of_analytic_lem MatrixLinearNs768.PolynomialRingsNs14.core_arithmetic_eq_lem_5062 a _ _ (core_arithmetic_eq_lem_17012 (i := 3) core_arithmetic_eq_lem_16344) (core_arithmetic_eq_lem_11902 s a s.height 2)
            (core_arithmetic_eq_lem_9884 s a 1) (core_arithmetic_eq_lem_5068 s a) (core_arithmetic_eq_lem_11902 s a s.inverse 2)
            (s.factor a _ _ (core_arithmetic_eq_lem_17012 (i := 1) core_arithmetic_eq_lem_16344) (core_arithmetic_eq_lem_11902 s a s.root 0) (core_arithmetic_eq_lem_11902 s a s.height 0)))
          (core_arithmetic_eq_lem_22202 (MatrixLinearNs2526.matrix_linear_eq_lem_4424 MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.core_arithmetic_ne_zero_lem_464 MatrixLinearNs2526.matrix_linear_eq_lem_6808
            MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32) MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.artin_galois_eq_lem_1400 a _ _ (core_arithmetic_eq_lem_17012 (i := 1) core_arithmetic_eq_lem_16344)
            (matrix_linear_eq_lem_2622 PolynomialRingsNs86.matrix_linear_eq_lem_1614 PolynomialRingsNs10.mvpoly_poly_eq_lem_2412 a _ _ (core_arithmetic_eq_lem_17012 (i := 0) core_arithmetic_eq_lem_16344)))
          absDef_402.1 absDef_402.2)
        (core_arithmetic_eq_lem_6220 a) (t.next EffectiveForm.PolynomialRingsNs70.core_arithmetic_prop_lem_2 a _ _ (core_arithmetic_eq_lem_17012 (i := 0) core_arithmetic_eq_lem_16344)))
      (t.val_fld_32 a _ _ (core_arithmetic_eq_lem_17012 (i := 2) core_arithmetic_eq_lem_16344) (core_arithmetic_eq_lem_11902 s a s.root 1) (core_arithmetic_eq_lem_9884 s a 0))

theorem core_arithmetic_eq_lem_5712 (t : CoreArithmeticNs2310) (frames : IsWittSubspaceEqPred1382) : IsCoreArithmeticEqPred370 :=
  have s := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  ⟨ExplicitInequalities.polynomial_rings_eq_lem_3940 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400 _
      (t.dual core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 WittSubspaceNs1084.witt_subspace_eq_lem_2602 WittSubspaceNs1084.log_eq_lem_46 matrix_linear_eq_lem_14080 s.kernel
        s.parameters mvpoly_poly_exists_lem_256 witt_subspace_eq_lem_1628 t.field t.quot frames),
    t.ideal_exists_of_mvpoly_poly_lem_16 core_arithmetic_eq_lem_16780 core_arithmetic_eq_lem_16344 witt_subspace_eq_lem_2586 t.quot t.gradient
      (abs_eq_zero_lem_98 core_arithmetic_eq_lem_5504) frames, t.sum_eq_lem_2612 core_arithmetic_eq_lem_16780 t.quot frames⟩

end Arithmetic2.PointBounds
