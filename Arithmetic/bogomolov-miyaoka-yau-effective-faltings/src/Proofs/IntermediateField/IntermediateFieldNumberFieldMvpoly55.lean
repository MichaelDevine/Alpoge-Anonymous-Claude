module
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationDefs3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain IntermediateField Module aux_sym_4157

def AuxNs5508 (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def conductorSize_2 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def numberFieldFinrankFinsetDef_22 (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → aux_sym_6463.V.aux_sym_6047 (AlgebraicClosure F) L →
      aux_sym_6463.V.aux_sym_2928 (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, auxDef_2097 K (AlgebraicClosure F) L l) →
        AuxNs5508 F K (8 * g - 8) (A * conductorSize_2 F S)

def auxDef_10040 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, numberFieldFinrankFinsetDef_22 g d A

end aux_sym_5167.aux_sym_3096
