import Proofs.SchemesCurves.ArtinGaloisNs780FinPlaceDet

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

def IsAbsSumNeZeroPred6 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def CoreArithmeticNs186 (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def CoreArithmeticNs1526 : Prop := CoreArithmeticNs186 fun K F _ _ _ D a _ => IsDerivNormExistsPred D → MatrixLinearNs232 K F → ArtinGaloisNs1314 D → ArtinGaloisNs1284.CoreArithmeticOneNs D a → IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 a)
def IsSchemesCurvesEqPred318 : Prop := ConvexMeasureNs16 fun p _ F _ _ D => p = 2 → IsDerivNormExistsPred D ∧ MatrixLinearNs232 (PadicAlgCl p) F ∧ ArtinGaloisNs1314 D
def ConvexMeasureNs60 : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ IsPolynomialRingsEqPred1046 fun i => (u i : R)}.Finite

def ExpanderPlaquetteDuality : Prop := CoreArithmeticNs186 fun K F _ _ _ _ a _ => MatrixLinearNs232 K F → Transcendental K (a 1) → Spec K (a 1)
def IsSchemesCurvesEqPred100 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : MatrixLinearNs52 l D), A.ConvexMeasureNs1206 → IsDerivNormExistsPred D →
  MatrixLinearNs232 (PadicAlgCl p) F → ArtinGaloisNs1314 D
def IsSchemesCurvesEqPred4 : Prop := CoreArithmeticNs186 fun _ _ _ _ _ D a la => ArtinGaloisNs1314 D → ConvexMeasureNs30 D a la → CoreArithmeticNs106 D a la
def IsMatrixLinearExistsPred472 : Prop := CoreArithmeticNs186 fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → IsDerivNormExistsPred D → MatrixLinearNs232 K F → ArtinGaloisNs1314 D → ArtinGaloisNs1284.CoreArithmeticOneNs D a →
  ∃ i la, let b := ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    ConvexMeasureNs30 D b' la ∧ (ArtinGaloisNs1996 K b' ∨ PlaquetteModels K b' ∧ CoreArithmeticNs2236 K b')
def One : Prop := CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → ArtinGaloisNs1996 K a ∨ PlaquetteModels K a → ¬ IsMatrixLinearPropPred40 K a → WittSubspaceNs1036 K a
def IsArtinGaloisLePred188 : Prop := CoreArithmeticNs186 fun K F _ _ _ D a la => SchemesCurvesNs180 D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  ArtinGaloisFramesNs K (a 1) (sum_eq_lem_636 a ^ 2 + algebraMap K F j * sum_eq_lem_636 a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  ArtinGaloisFramesNs K (a 1) (schemesCurvesDef_700 a ^ 2 + algebraMap K F j * schemesCurvesDef_700 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (polynomialRingsDef_1072 D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (polynomialRingsDef_1072 D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (polynomialRingsDef_1072 D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def CoreArithmeticNs6 : Prop := CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → WittSubspaceNs1036 K a →
  CoreArithmeticNs3040 D a la ∧ CoreArithmeticNs2110 K (a 1) (a 0) (a 1) (a 2) (convex_measure_le_lem_54 (1 / 2))
def CoreArithmeticNs128 : Prop := CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → CoreArithmeticNs2236 K a → ¬ IsMatrixLinearPropPred40 K a
def MatrixLinearNs2836 : Prop := CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → CoreArithmeticNs3040 D a la → MatrixLinearExpansionNs K a (convex_measure_le_lem_54 (1 / 2)) →
  ∃ r < convex_measure_le_lem_54 (1 / 2), MatrixLinearExpansionNs K a r
def PolynomialRingsNs100 : Prop := CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → CoreArithmeticNs3040 D a la → ∀ r < convex_measure_le_lem_54 (1 / 2), MatrixLinearExpansionNs K a r →
  MatrixLinearExpansionNs K a (convex_measure_le_lem_54 (7 / 4))
def CombinatoricsGraphNs314 : Prop := CoreArithmeticNs186 fun K _ _ _ _ D a la => SchemesCurvesNs180 D a la → CoreArithmeticNs3040 D a la → MatrixLinearExpansionNs K a (convex_measure_le_lem_54 (7 / 4)) → IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 a)

def IsSchemesCurvesEqPred300 : Prop := ExpanderPlaquetteDuality → IsCoreArithmeticEqPred2424 → LevelSeven.PolynomialRingsNs1300 → IsSchemesCurvesEqPred100
def IsSchemesCurvesEqPred62 : Prop := IsPrimeNormExistsPred4 → ArtinGaloisNs80 → IsArtinGaloisNePred4 → IsNormExistsPred92 → IsNormExistsPred86 → IsSchemesCurvesEqPred100 → IsSchemesCurvesEqPred318
def IsMatrixLinearEqPred1262 : Prop := ArtinGaloisNs1284.MatrixLinearNs100 → ArtinGaloisNs1284.Choice → ArtinGaloisNs1284.IsWittSubspaceEqPred → ArtinGaloisNs1284.MatrixLinearNs758 → ArtinGaloisNs1284.CoreArithmeticNs3244 → ArtinGaloisNs1284.ConvexMeasureNs8 → IsMatrixLinearExistsPred472
def IsCombinatoricsGraphEqPred : Prop := IsArtinGaloisLePred188 → CoreArithmeticNs6
def IsWittSubspaceEqPred640 : Prop := IsArtinGaloisLePred188 → CoreArithmeticNs128
def IsSchemesCurvesEqPred138 : Prop := ExpanderPlaquetteDuality → IsSchemesCurvesEqPred4 → IsMatrixLinearExistsPred472 → One → CoreArithmeticNs6 → CoreArithmeticNs128 → MatrixLinearNs2836 → PolynomialRingsNs100 → CombinatoricsGraphNs314 → CoreArithmeticNs1526
def IsSchemesCurvesEqPred316 : Prop := CoreArithmeticNs2430 → IsSchemesCurvesEqPred318 → ArtinGaloisNs1284.MatrixLinearNs758 → ArtinGaloisNs1284.ArtinGaloisStruct166 → CoreArithmeticNs1526 → ConvexMeasureNs60 → IsAbsSumNeZeroPred6

theorem schemes_curves_prop_lem_1152 (r : ArtinGaloisNs1284.MatrixLinearNs100) (c : ArtinGaloisNs1284.Choice) (t : ArtinGaloisNs1284.IsWittSubspaceEqPred) (w : ArtinGaloisNs1284.MatrixLinearNs758) (p : ArtinGaloisNs1284.CoreArithmeticNs3244)
    (y : ArtinGaloisNs1284.ConvexMeasureNs8) (h1 : ExpanderPlaquetteDuality) (h2 : IsSchemesCurvesEqPred4) (h3 : IsMatrixLinearEqPred1262) (h4 : One) (h5 : IsArtinGaloisLePred188) (core_arithmetic_eq_lem_23628 : IsCombinatoricsGraphEqPred)
    (h7 : IsWittSubspaceEqPred640) (h_dvd_hyp_98 : MatrixLinearNs2836) (h_eq_hyp_32 : PolynomialRingsNs100) (h_step_hyp_48100 : CombinatoricsGraphNs314) (h_step_hyp_13094 : IsSchemesCurvesEqPred138) : CoreArithmeticNs1526 :=
  h_step_hyp_13094 h1 h2 (h3 r c t w p y) h4 (core_arithmetic_eq_lem_23628 h5) (h7 h5) h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100

end Arithmetic2.ArtinGaloisNs780
