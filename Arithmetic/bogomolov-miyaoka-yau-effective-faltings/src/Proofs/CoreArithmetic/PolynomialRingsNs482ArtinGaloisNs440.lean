import Proofs.WittSubspace.PolynomialRingsNs482PolynomialRingsNs232

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus.PolynomialRingsNs50

def ArtinGaloisNs440 : Prop := ArtinGaloisNs1256 → IdealMatrixDetStruct → CombinatoricsGraphNs18

def IsMonoEqPred : Prop := PolynomialRingsNs1300 → IsMvpolyPolyLogHeightExistsPred48

def IsCoreArithmeticEqPred1412 : Prop := PolynomialRingsNs1300 → ArtinGaloisNs3152

def IsCoreArithmeticEqPred1336 : Prop := PolynomialRingsNs1300 → PolynomialRingsNs2032

def IsCoreArithmeticEqPred464 : Prop := ArtinGaloisNs1256 → ConvexMeasureNs706

def IsCoreArithmeticEqPred1834 : Prop := ArtinGaloisNs1256 → ConvexMeasureNs706 → CoreArithmeticNs2700

def IsCoreArithmeticEqPred186 : Prop := ConvexMeasureNs20 → PolynomialRingsNs634

def IsCoreArithmeticEqPred2600 : Prop := PolynomialRingsNs634 → IsIdealLinIndepSubmoduleExistsPred

def ArtinGaloisNs1072 : Prop := ArtinGaloisNs1256 → IsMvpolyPolySumExistsPred2

def IsCoreArithmeticEqPred1900 : Prop := PolynomialRingsNs634 → IsMvpolyPolySumExistsPred2 → MatrixLinearNs8

def IsCoreArithmeticEqPred532 : Prop := ConvexMeasureNs20 → MatrixLinearNs8 → PlaneModel

def IsCoreArithmeticEqPred92 : Prop := ConvexMeasureNs20 → PolynomialRingsNs634 → IsMvpolyPolySumExistsPred2 → PlaneModel → IsWittSubspaceExistsPred34

def IsCoreArithmeticEqPred2748 : Prop := ConvexMeasureNs20 → MatrixLinearNs148

def IsCoreArithmeticEqPred1288 : Prop := ConvexMeasureNs20 → MatrixLinearNs148 → IsPrimeEqPred128

def IsCoreArithmeticEqPred330 : Prop := ConvexMeasureNs20 → IsPrimeEqPred128 → IsCoreArithmeticIffPred34

def IsCoreArithmeticEqPred152 : Prop := ConvexMeasureNs20 → PolynomialRingsNs634 → IsIdealLinIndepSubmoduleExistsPred → PlaneModel → IsWittSubspaceExistsPred34 → MatrixLinearNs148 → IsPrimeEqPred128 →
    SchemesCurvesNs12

def IsCoreArithmeticEqPred878 : Prop := MatrixLinearNs110.LogHeightFinrankStruct28 → MatrixLinearNs110.FinPlaceInjStruct4 → CombinatoricsGraphNs18 → IsMvpolyPolyLogHeightExistsPred48 → ArtinGaloisNs3152 →
    PolynomialRingsNs2032 → CoreArithmeticNs2700 → SchemesCurvesNs12 → IsWittSubspaceLePred24

def IsPolynomialRingsLePred92 : Prop := IsWittSubspaceLePred24 → CoreArithmeticNs3310

structure WittSubspaceNs1034 : Prop where
  polynomialRingsDef_800 : ArtinGaloisNs1256
  weighted_homog_eq_lem_30 : IdealMatrixDetStruct
  discriminant : ArtinGaloisNs440
  det_ne_zero_lem_178 : PolynomialRingsNs1300
  val_fld_4200 : IsMonoEqPred
  nodal : IsCoreArithmeticEqPred1412
  val_fld_1716 : IsCoreArithmeticEqPred1336
  measurable_det_deriv_subset_lem : IsCoreArithmeticEqPred464
  val_fld_3618 : IsCoreArithmeticEqPred1834
  val_fld_926 : IsCoreArithmeticEqPred186
  position : IsCoreArithmeticEqPred2600
  kernel : ArtinGaloisNs1072
  cech : IsCoreArithmeticEqPred1900
  val_fld_38 : IsCoreArithmeticEqPred532
  val_fld_716 : IsCoreArithmeticEqPred92
  val_fld_1270 : IsCoreArithmeticEqPred2748
  schemes_curves_eq_lem_654 : IsCoreArithmeticEqPred1288
  core_arithmetic_eq_lem_4054 : IsCoreArithmeticEqPred330
  pointed : IsCoreArithmeticEqPred152
  val_fld_4860 : IsCoreArithmeticEqPred878
  core_arithmetic_eq_lem_2052 : IsPolynomialRingsLePred92

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034)
    (val_fld_3110 : MatrixLinearNs110.LogHeightFinrankStruct28)
    (h_step_hyp_34770 : MatrixLinearNs110.FinPlaceInjStruct4)
    (cells : ConvexMeasureNs20) : CoreArithmeticNs3310 ∧ IsCoreArithmeticIffPred34 := by
  have polynomialRingsDef_800 : ArtinGaloisNs1256 := s.polynomialRingsDef_800
  have weighted_homog_eq_lem_30 : IdealMatrixDetStruct := s.weighted_homog_eq_lem_30
  have discriminant : CombinatoricsGraphNs18 := s.discriminant polynomialRingsDef_800 weighted_homog_eq_lem_30
  have det_ne_zero_lem_178 : PolynomialRingsNs1300 := s.det_ne_zero_lem_178
  have val_fld_4200 : IsMvpolyPolyLogHeightExistsPred48 := s.val_fld_4200 det_ne_zero_lem_178
  have nodal : ArtinGaloisNs3152 := s.nodal det_ne_zero_lem_178
  have val_fld_1716 : PolynomialRingsNs2032 := s.val_fld_1716 det_ne_zero_lem_178
  have measurable_det_deriv_subset_lem : ConvexMeasureNs706 := s.measurable_det_deriv_subset_lem polynomialRingsDef_800
  have val_fld_3618 : CoreArithmeticNs2700 := s.val_fld_3618 polynomialRingsDef_800 measurable_det_deriv_subset_lem
  have val_fld_926 : PolynomialRingsNs634 := s.val_fld_926 cells
  have position : IsIdealLinIndepSubmoduleExistsPred := s.position val_fld_926
  have kernel : IsMvpolyPolySumExistsPred2 := s.kernel polynomialRingsDef_800
  have cech : MatrixLinearNs8 := s.cech val_fld_926 kernel
  have val_fld_38 : PlaneModel := s.val_fld_38 cells cech
  have val_fld_716 : IsWittSubspaceExistsPred34 := s.val_fld_716
    cells val_fld_926 kernel val_fld_38
  have val_fld_1270 : MatrixLinearNs148 := s.val_fld_1270 cells
  have schemes_curves_eq_lem_654 : IsPrimeEqPred128 := s.schemes_curves_eq_lem_654 cells val_fld_1270
  have core_arithmetic_eq_lem_4054 : IsCoreArithmeticIffPred34 := s.core_arithmetic_eq_lem_4054 cells schemes_curves_eq_lem_654
  have pointed : SchemesCurvesNs12 := s.pointed
    cells val_fld_926 position val_fld_38 val_fld_716 val_fld_1270 schemes_curves_eq_lem_654
  have val_fld_4860 : IsWittSubspaceLePred24 := s.val_fld_4860
    val_fld_3110 h_step_hyp_34770 discriminant val_fld_4200 nodal val_fld_1716 val_fld_3618 pointed
  have core_arithmetic_eq_lem_2052 : CoreArithmeticNs3310 := s.core_arithmetic_eq_lem_2052 val_fld_4860
  exact ⟨core_arithmetic_eq_lem_2052, core_arithmetic_eq_lem_4054⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs482
