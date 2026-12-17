module
public import Proofs.Polynomial.PolyCoeff3
public import Proofs.WittVector.WittNumberFieldMvpoly21
public import Proofs.Polynomial.PolyPrimeLog

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

def polyCoeffDef_5 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(polyFinsetCardDef_6 f k X : ℝ) - polySumDef_29 f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - auxDef_898 f.natDegree A / 2)

def auxDef_11166 (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def AuxNs3668 : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), polyCoeffDef_50 Cb → polyCoeffDef_44 S →
    polyCoeffDef_5 (auxDef_11166 Cb S)

end aux_sym_5167.AuxNs6011.AuxNs3439
