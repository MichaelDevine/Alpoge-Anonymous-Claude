module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs112

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField IsDedekindDomain IntermediateField Module AbcStatement

def HasPlaneModel (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def conductorSize (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def FinrankStruct112 (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → ArtinGaloisNs1868.V.CoreArithmeticNs2252 (AlgebraicClosure F) L →
      ArtinGaloisNs1868.V.genus (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, IsMvpolyPolyPropPred52 K (AlgebraicClosure F) L l) →
        HasPlaneModel F K (8 * g - 8) (A * conductorSize F S)

def IsPolynomialRingsExistsPred362 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, FinrankStruct112 g d A

end Arithmetic2.CurveReduction
