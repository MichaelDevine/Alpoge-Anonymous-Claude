module
public import Proofs.CoreArithmetic.ExplicitInequalitiesAbelianHeights282

@[expose] public section

open Polynomial

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def IsPolynomialRingsLePred34 : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * abelianHeightsDef_282 b ^ s) * (2000 * abelianHeightsDef_282 b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def MvpolyPolySuppStruct6 : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def IsCoeffNatDegNormEqZeroPred : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
