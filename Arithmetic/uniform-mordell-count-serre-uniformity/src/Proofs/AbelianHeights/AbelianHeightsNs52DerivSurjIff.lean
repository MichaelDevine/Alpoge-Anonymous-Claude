module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open AbcStatement Module Matrix
open scoped Classical

def IsDerivSurjIffPred : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def IsAbelianHeightsEqPred1108 : Prop := IsSurjIffPred2 → IsDerivSurjIffPred

def AbelianHeightsNs568 : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def IsDerivExistsPred20 : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, ArtinGaloisNs2306 Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def IsAbelianHeightsPropPred10 {W : WeierstrassCurve Algebraic2} (σ : Algebraic2 ≃ₐ[ℚ] Algebraic2)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def AbelianHeightsNs404 : Prop :=
  ∀ (W : WeierstrassCurve Algebraic2) (σ : Algebraic2 ≃ₐ[ℚ] Algebraic2), W.map (σ : Algebraic2 →+* Algebraic2) = W →
    ∀ P Q P' Q' : W.toAffine.Point, IsAbelianHeightsPropPred10 σ P P' → IsAbelianHeightsPropPred10 σ Q Q' → IsAbelianHeightsPropPred10 σ (P + Q) (P' + Q')

def IsPrimeExistsPred60 : Prop :=
  ∀ (W : WeierstrassCurve Algebraic2) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap Algebraic2 ℂ)).toAffine.Point) = 0 →
      (∃ x' : Algebraic2, (x' : ℂ) = x) ∧ ∃ y' : Algebraic2, (y' : ℂ) = y

def ArtinGaloisNs2672 : Prop := IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → PrimeProdZmodStruct → IsPrimeExistsPred60

def IsDerivPrimeInjExistsPred : Prop :=
  ∀ (W : WeierstrassCurve Algebraic2) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    IsAbelianHeightsEqPred336 (W.map (algebraMap Algebraic2 ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic2),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a)) ∧
      ∀ (σ : Algebraic2 ≃ₐ[ℚ] Algebraic2) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : Algebraic2 →+* Algebraic2) = W →
        (∀ (u v : Algebraic2) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, IsAbelianHeightsPropPred10 σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def AbelianHeightsNs452 : Prop :=
  IsDerivSurjIffPred → IsPrimeExistsPred60 → AbelianHeightsNs404 → IsDerivPrimeInjExistsPred

def FinrankMatrixPrimeStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* Algebraic2) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ IsMatrixZmodExistsPred4 W p →
      ∃ (K : IntermediateField ℚ Algebraic2) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ IsMatrixZmodExistsPred A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, IsAbelianHeightsPropPred10 σ (e a) (e (a ᵥ* g))

def IsAbelianHeightsEqPred950 : Prop := FinrankMatrixPrimeStruct2 → FinrankMatrixPrimeStruct

def ArtinGaloisNs1904 : Prop :=
  ∀ (K : IntermediateField ℚ Algebraic2) (δ : Algebraic2) (f : Polynomial Algebraic2), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ Algebraic2, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def IsAbelianHeightsEqPred172 : Prop :=
  IsAbelianHeightsExistsPred252 → AbelianHeightsNs568 → IsDerivExistsPred20 → FinrankMatrixPrimeStruct → ArtinGaloisNs1904 →
    IsDerivPrimeInjExistsPred → FinrankMatrixPrimeStruct4

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
