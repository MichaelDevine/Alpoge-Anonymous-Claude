import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3

namespace AuxNs288

open NumberField IsDedekindDomain

noncomputable section

def galoisNumberFieldFinrankDef_7 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) - cardDef_108 σ * aux_sym_7591 x| ≤
      C * cardDef_108 σ * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x)

def galoisNumberFieldFinrankDef_8 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ galoisNumberFieldIdealDef σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * numberFieldLogDef_3 L ^ 2

end

end AuxNs288
