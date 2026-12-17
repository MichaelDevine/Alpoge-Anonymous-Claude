import Proofs.NumberField.NumberFieldMvpolyPoly21
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation4

noncomputable section
namespace aux_sym_5167.AuxNs4205
open NumberField Polynomial D

def AuxNs166 : Prop := ∀ a N d : ℕ, AuxNs5300 a N d ((15 * a * N * d : ℝ) ^ (7 * 10 ^ 15 * d))

def AuxNs3378 : Prop := ∀ N m d : ℕ, SuperellipticConditionInternal N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      aux_sym_4157.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (10 ^ 16 * d) * (1 + auxDef_24 f + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_114 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, auxDef_101 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      aux_sym_4157.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (10 ^ 16 * d) * (1 + mvpolyCoeffSumDef G + Real.log |(discr F : ℝ)|)

def AuxNs1909 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AuxNs5932.aux_sym_4014)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    AuxNs5932.auxDef_9401 (MvPolynomial.map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      aux_sym_4157.ht (P j) ≤ (15 * δ * d : ℝ) ^ (10 ^ 17 * d) * (1 + H + Real.log |(discr K : ℝ)|)

end aux_sym_5167.AuxNs4205
