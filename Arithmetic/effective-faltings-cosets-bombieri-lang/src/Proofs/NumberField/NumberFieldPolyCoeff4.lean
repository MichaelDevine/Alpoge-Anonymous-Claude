module
public import Proofs.NumberField.NumberFieldMvpolyPoly78
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank

@[expose] public section

namespace AuxNs3019

open Real Polynomial aux_sym_4157 NumberField

def polyCoeffDef_9 (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, 2 ≤ H → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ M f.natDegree n * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)

end AuxNs3019
