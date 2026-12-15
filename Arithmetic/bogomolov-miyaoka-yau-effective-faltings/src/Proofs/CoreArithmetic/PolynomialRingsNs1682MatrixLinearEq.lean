import Proofs.PolynomialRings.PolynomialRingsNs1682Sum586

open Arithmetic2.ArtinGaloisNs2112

namespace Arithmetic2.PolynomialRingsNs1682

def IsMatrixLinearEqPred1202 : Prop := IsContIntegrableCompactEqZeroPred → CoreArithmeticNs2976

def IsCoreArithmeticEqPred34 : Prop := IsContIntegrableCompactEqZeroPred → CoreArithmeticNs2976 → CoreArithmeticNs194 → IsConvexMeasureEqZeroPred

def IsArtinGaloisEqPred162 : Prop := WittSubspaceNs30 → Dual

def IsCoreArithmeticEqPred1604 : Prop := MvpolyPolyStruct206 → SumStruct176

def IsCoreArithmeticEqPred646 : Prop := SumStruct176 → PolynomialRingsStruct194

def IsCoreArithmeticEqPred326 : Prop := ArtinGaloisCoreNs → WittSubspaceStruct6 → SurjValStruct

def IsMatrixLinearEqPred518 : Prop := ArtinGaloisCoreNs → MvpolyPolyStruct206 → SumStruct176 → SumStruct164 → MatrixLinearNs30 → SurjValStruct → CoreArithmeticNs2216

def IsWittSubspaceEqPred1540 : Prop := IdealPrimeValStruct → ArtinGaloisCoreNs → ValStruct42 → Dual → SumStruct164 → PolynomialRingsStruct194 → CoreArithmeticNs2216 → Bounded2

def IsCoreArithmeticEqPred1970 : Prop := IsPolynomialRingsExistsPred88 → SchemesCurvesNs258

def IsCoreArithmeticEqPred2824 : Prop := PolynomialRingsNs504 → IsDerivSurjExistsPred → SchemesCurvesNs258 → MvpolyPolyStruct362 → IsArtinGaloisExistsPred468

def IsCoreArithmeticEqPred376 : Prop := SchemesCurvesNs258 → DerivStruct12

def IsCoreArithmeticEqPred1576 : Prop := SchemesCurvesNs258 → CoreArithmeticNs3364 → DerivStruct12 → PolynomialRingsNs66

def IsCoreArithmeticEqPred1582 : Prop := SumStruct164 → SchemesCurvesNs258 → DerivStruct12 → DerivSumProdStruct

def IsCoreArithmeticEqPred1636 : Prop := SumStruct176 → SchemesCurvesNs258 → ProdStruct

def IsCoreArithmeticEqPred290 : Prop := IsConvexMeasureEqZeroPred → IsSumExistsPred6 → SumStruct176 → SchemesCurvesNs258 → CoreArithmeticNs3364 → MvpolyPolyStruct362 → IsArtinGaloisExistsPred468 → DerivStruct12
    → PolynomialRingsNs66 → DerivSumProdStruct → ProdStruct → PolynomialRingsStruct456

def IsCoreArithmeticEqPred1592 : Prop := PolynomialRingsStruct386 → MvpolyPolyStruct206 → Dual → IsMatrixLinearExistsPred6 → CoreArithmeticNs144 → WittSubspaceNs378 → MatrixLinearStruct176 → Closed2 → SumStruct126

def IsCoreArithmeticEqPred2326 : Prop := PolynomialRingsStruct386 → MvpolyPolyStruct206 → Dual → IsMatrixLinearExistsPred6 → CoreArithmeticNs144 → ComplexAnalyticNs2 → MatrixLinearNs2902 → SumStruct126 → PolynomialRingsStruct8

def IsCoreArithmeticEqPred130 : Prop := PolynomialRingsStruct386 → MvpolyPolyStruct206 → Dual → PolynomialRingsStruct276

def IsCoreArithmeticEqPred1342 : Prop := MvpolyPolyStruct206 → MatrixLinearNs2902 → PolynomialRingsStruct8 → PolynomialRingsStruct276 → CoreArithmeticStruct126

def IsCoreArithmeticEqPred162 : Prop := MvpolyPolyStruct206 → PolynomialRingsStruct8 → PolynomialRingsStruct276 → PolynomialRingsNs368

def IsCoreArithmeticEqPred758 : Prop := CoreArithmeticNs2600 → PrimeStruct16 → ArtinGaloisStruct546 → PolynomialRingsNs368 → PolynomialRingsStruct436 → CoreArithmeticStruct26

def IsCoreArithmeticEqPred2624 : Prop := IsCoreArithmeticLePred478 → PolynomialRingsStruct386 → CoreArithmeticNs2600 → PolynomialRingsStruct442 → ArtinGaloisStruct636 → PolynomialRingsNs368 →
    PolynomialRingsStruct436 → CoreArithmeticStruct410

structure WittSubspaceNs958 : Prop where
  monomial : IdealPrimeValStruct
  equations : PolynomialRingsNs504
  differentials : WittSubspaceNs30
  parameters : IsCoreArithmeticLePred478
  trdeg : PolynomialRingsStruct386
  centre : CoreArithmeticNs2600
  discrete : ArtinGaloisCoreNs
  matrix_linear_mem_of_val_lem : ValStruct42
  dependent : WittSubspaceStruct6
  wittSubspaceDef_616 : IsPolynomialRingsExistsPred88
  val_fld_2418 : PrimeStruct16
  artin_galois_eq_lem_3864 : PolynomialRingsStruct442
  artin_galois_eq_lem_3644 : ArtinGaloisStruct546
  artin_galois_eq_lem_9600 : ArtinGaloisStruct636

structure WittSubspaceNs1034 : Prop where
  val_fld_5626 : IsContIntegrableCompactEqZeroPred
  parts : IsMatrixLinearEqPred1202
  change : CoreArithmeticNs194
  prop_fld_1966 : IsCoreArithmeticEqPred34
  partition : IsSumExistsPred6
  implicit : IsDerivSurjExistsPred
  val_fld_898 : MvpolyPolyStruct206
  dual : IsArtinGaloisEqPred162
  val_fld_3860 : IsCoreArithmeticEqPred1604
  val_fld_3124 : SumStruct164
  transport : IsMatrixLinearExistsPred6
  extend : CoreArithmeticNs144
  embed : WittSubspaceNs378
  mvpolyPolyMvpolyDef_172 : MatrixLinearStruct176
  val_fld_3168 : IsCoreArithmeticEqPred646
  split : MatrixLinearNs30
  residueField : IsCoreArithmeticEqPred326
  residue : IsMatrixLinearEqPred518
  bounded : IsWittSubspaceEqPred1540
  core_arithmetic_eq_lem_6184 : IsCoreArithmeticEqPred1970
  scale : CoreArithmeticNs3364
  val_fld_3032 : MvpolyPolyStruct362
  core_arithmetic_eq_lem_4258 : IsCoreArithmeticEqPred2824
  mvpolyPolyDef_402 : IsCoreArithmeticEqPred376
  transition : IsCoreArithmeticEqPred1576
  val_fld_3416 : IsCoreArithmeticEqPred1582
  overlap : IsCoreArithmeticEqPred1636
  val_fld_5630 : IsCoreArithmeticEqPred290
  witt_subspace_eq_lem_1198 : IsCoreArithmeticEqPred1592
  root : ComplexAnalyticNs2
  val_fld_3624 : MatrixLinearNs2902
  wedge : IsCoreArithmeticEqPred2326
  decompose : IsCoreArithmeticEqPred130
  witt_subspace_eq_lem_552 : IsCoreArithmeticEqPred1342
  core_arithmetic_eq_lem_936 : IsCoreArithmeticEqPred162
  val_fld_2846 : PolynomialRingsStruct436
  witt_subspace_eq_lem_764 : IsCoreArithmeticEqPred758
  fin_place_abs_exists_lem_4 : IsCoreArithmeticEqPred2624

theorem core_arithmetic_eq_lem_5108 (bounded : Bounded2) (val_fld_5630 : PolynomialRingsStruct456) : Closed2 := by
  have step : ∀ p, (∀ p', p = p' + 1 → PolynomialRingsStruct252 p') → PolynomialRingsStruct252 p := fun p ih K _ _ t c y D _ hK hn hω _ =>
    (bounded K p t c y ih hK hn hω).elim fun X hX => val_fld_5630 K X p t c y D hn hX.1 hX.2
  intro p
  induction p with
  | zero => exact step 0 fun _ h => absurd h (by omega)
  | succ p ih => exact step _ fun _ h => Nat.succ_injective h ▸ ih

theorem core_arithmetic_prop_lem_1368 (i : WittSubspaceNs958) (s : WittSubspaceNs1034) :
    SumStruct126 ∧ CoreArithmeticStruct126 ∧ PolynomialRingsNs368 ∧ CoreArithmeticStruct26 ∧ CoreArithmeticStruct410 := by
  have val_fld_5626 : IsContIntegrableCompactEqZeroPred := s.val_fld_5626
  have parts : CoreArithmeticNs2976 := s.parts val_fld_5626
  have change : CoreArithmeticNs194 := s.change
  have prop_fld_1966 : IsConvexMeasureEqZeroPred := s.prop_fld_1966 val_fld_5626 parts change
  have partition : IsSumExistsPred6 := s.partition
  have implicit : IsDerivSurjExistsPred := s.implicit
  have val_fld_898 : MvpolyPolyStruct206 := s.val_fld_898
  have dual : Dual := s.dual i.differentials
  have val_fld_3860 : SumStruct176 := s.val_fld_3860 val_fld_898
  have val_fld_3124 : SumStruct164 := s.val_fld_3124
  have transport : IsMatrixLinearExistsPred6 := s.transport
  have extend : CoreArithmeticNs144 := s.extend
  have embed : WittSubspaceNs378 := s.embed
  have mvpolyPolyMvpolyDef_172 : MatrixLinearStruct176 := s.mvpolyPolyMvpolyDef_172
  have val_fld_3168 : PolynomialRingsStruct194 := s.val_fld_3168 val_fld_3860
  have split : MatrixLinearNs30 := s.split
  have residueField : SurjValStruct := s.residueField i.discrete i.dependent
  have residue : CoreArithmeticNs2216 := s.residue i.discrete val_fld_898 val_fld_3860 val_fld_3124 split residueField
  have bounded : Bounded2 := s.bounded i.monomial i.discrete i.matrix_linear_mem_of_val_lem dual val_fld_3124 val_fld_3168 residue
  have core_arithmetic_eq_lem_6184 : SchemesCurvesNs258 := s.core_arithmetic_eq_lem_6184 i.wittSubspaceDef_616
  have scale : CoreArithmeticNs3364 := s.scale
  have val_fld_3032 : MvpolyPolyStruct362 := s.val_fld_3032
  have core_arithmetic_eq_lem_4258 : IsArtinGaloisExistsPred468 := s.core_arithmetic_eq_lem_4258 i.equations implicit core_arithmetic_eq_lem_6184 val_fld_3032
  have mvpolyPolyDef_402 : DerivStruct12 := s.mvpolyPolyDef_402 core_arithmetic_eq_lem_6184
  have transition : PolynomialRingsNs66 := s.transition core_arithmetic_eq_lem_6184 scale mvpolyPolyDef_402
  have val_fld_3416 : DerivSumProdStruct := s.val_fld_3416 val_fld_3124 core_arithmetic_eq_lem_6184 mvpolyPolyDef_402
  have overlap : ProdStruct := s.overlap val_fld_3860 core_arithmetic_eq_lem_6184
  have val_fld_5630 : PolynomialRingsStruct456 := s.val_fld_5630 prop_fld_1966 partition val_fld_3860 core_arithmetic_eq_lem_6184 scale val_fld_3032 core_arithmetic_eq_lem_4258 mvpolyPolyDef_402
    transition val_fld_3416 overlap
  have closed : Closed2 := core_arithmetic_eq_lem_5108 bounded val_fld_5630
  have witt_subspace_eq_lem_1198 : SumStruct126 := s.witt_subspace_eq_lem_1198 i.trdeg val_fld_898 dual transport extend embed mvpolyPolyMvpolyDef_172 closed
  have root : ComplexAnalyticNs2 := s.root
  have val_fld_3624 : MatrixLinearNs2902 := s.val_fld_3624
  have wedge : PolynomialRingsStruct8 := s.wedge i.trdeg val_fld_898 dual transport extend root val_fld_3624 witt_subspace_eq_lem_1198
  have decompose : PolynomialRingsStruct276 := s.decompose i.trdeg val_fld_898 dual
  have witt_subspace_eq_lem_552 : CoreArithmeticStruct126 := s.witt_subspace_eq_lem_552 val_fld_898 val_fld_3624 wedge decompose
  have core_arithmetic_eq_lem_936 : PolynomialRingsNs368 := s.core_arithmetic_eq_lem_936 val_fld_898 wedge decompose
  have val_fld_2846 : PolynomialRingsStruct436 := s.val_fld_2846
  have witt_subspace_eq_lem_764 : CoreArithmeticStruct26 := s.witt_subspace_eq_lem_764 i.centre i.val_fld_2418 i.artin_galois_eq_lem_3644 core_arithmetic_eq_lem_936
    val_fld_2846
  have fin_place_abs_exists_lem_4 : CoreArithmeticStruct410 := s.fin_place_abs_exists_lem_4 i.parameters i.trdeg i.centre i.artin_galois_eq_lem_3864
    i.artin_galois_eq_lem_9600 core_arithmetic_eq_lem_936 val_fld_2846
  exact ⟨witt_subspace_eq_lem_1198, witt_subspace_eq_lem_552, core_arithmetic_eq_lem_936, witt_subspace_eq_lem_764, fin_place_abs_exists_lem_4⟩

end Arithmetic2.PolynomialRingsNs1682
