module
public import Proofs.WittSubspace.FrameLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128
open Polynomial NumberField Height Module

abbrev mvpolyPolyDef_108 (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev combinatoricsGraphDef_64 (M n : ℕ) := MvPolynomial (Fin n) (mvpolyPolyDef_108 M)

abbrev IsSchemesCurvesExistsPred8 (M n : ℕ) := MvPolynomial (Fin n) (combinatoricsGraphDef_64 M n)

def IsMvpolyPolyCoeffLtPred2 (M : ℕ) : (mvpolyPolyDef_108 M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def sumDef_62 {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def derivDef_104 (M : ℕ) : mvpolyPolyDef_108 M := resultant (IsMvpolyPolyCoeffLtPred2 M) (derivative (IsMvpolyPolyCoeffLtPred2 M))

def mvpolyPolyDef_1340 {M n : ℕ} (i : Fin n) : IsSchemesCurvesExistsPred8 M n := MvPolynomial.C (MvPolynomial.X i)

def mvpolyPolyDef_290 {M n : ℕ} (i : Fin n) : IsSchemesCurvesExistsPred8 M n := MvPolynomial.X i

def idealDef_212 (M n N : ℕ) : Ideal (IsSchemesCurvesExistsPred8 M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    mvpolyPolyDef_290 i ^ N - ((IsMvpolyPolyCoeffLtPred2 M).map (algebraMap (mvpolyPolyDef_108 M) (IsSchemesCurvesExistsPred8 M n))).eval (mvpolyPolyDef_1340 i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def mvpolyPolyDef_808 (b : Fin M → F) : mvpolyPolyDef_108 M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def mvpolyPolyCoeffDef_16 (b : Fin M → F) (t : Fin n → F) : combinatoricsGraphDef_64 M n →+* F := MvPolynomial.eval₂Hom (mvpolyPolyDef_808 b) t

def mvpolyPolyDef_686 (b : Fin M → F) (t y : Fin n → F) : IsSchemesCurvesExistsPred8 M n →+* F := MvPolynomial.eval₂Hom (mvpolyPolyCoeffDef_16 b t) y

end Eval

def IsAbelianHeightsPropPred8 {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  MatrixLinearNs108 N M * ∑ i, wittSubspaceDef_406 (sumDef_62 b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128
