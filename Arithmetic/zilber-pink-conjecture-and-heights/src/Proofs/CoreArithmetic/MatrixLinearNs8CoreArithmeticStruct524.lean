module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248

def CoreArithmeticStruct524 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → matrixLinearDef_856 ι B),
    (CoreArithmeticNs2174 n c → CoreArithmeticNs2174 (n + 1) (IsCardSumLtPred c)) ∧
    (CoreArithmeticNs2596 μ c → CoreArithmeticNs2596 μ (IsCardSumLtPred c))

def CoreArithmeticStruct318 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → matrixLinearDef_856 ι B),
    IsCardSumLtPred (matrixLinearDef_1210 vertex c) + matrixLinearDef_1210 vertex (IsCardSumLtPred c) = c

def SuppCoeffStruct : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → matrixLinearDef_856 ι B),
    CoreArithmeticNs2174 n c → CoreArithmeticNs2596 μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    CoreArithmeticNs2174 (n - 1) (matrixLinearDef_1210 (IsMatrixLinearExistsPred502 i₀) c) ∧
      CoreArithmeticNs2596 μ (matrixLinearDef_1210 (IsMatrixLinearExistsPred502 i₀) c)

def CardStruct14 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → matrixLinearDef_856 ι B),
    CoreArithmeticNs2174 n c → CoreArithmeticNs2596 μ c → IsCardSumLtPred c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, CoreArithmeticNs2174 (n - 1) b ∧ CoreArithmeticNs2596 μ b ∧ IsCardSumLtPred b = c

def IsCoreArithmeticEqPred2694 : Prop :=
  CoreArithmeticStruct318.{u} → SuppCoeffStruct.{u} → CardStruct14.{u}

def IsCoreArithmeticEqPred3022 : Prop :=
  PolynomialRingsStruct128.{u} → CoreArithmeticStruct524.{u} → PolynomialRingsStruct132.{u} → PolynomialRingsStruct78.{u} →
    PolynomialRingsStruct280.{u} → PolynomialRingsStruct380.{u} → CardStruct14.{u} → CardStruct16.{u}

end Arithmetic2.AbelianHeights.MatrixLinearNs8
