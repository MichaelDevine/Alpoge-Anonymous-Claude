import Proofs.WittSubspace.AbelianHeightsNs338MatrixLinearNs108

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial NumberField PolynomialRingsNs1930.AbelianHeightsNs338

def CoreArithmeticNs3512 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
    (w' : AbsoluteValue L ℝ), IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def WittSubspaceNs858 : Prop :=
  PolynomialRingsNs2050 → FinrankCoeffProdStruct → PrimeCoeffNatDegStruct → CoeffNatDegStruct4 → CoreArithmeticNs3512 → ArtinGaloisNs2506

theorem polynomial_rings_eq_lem_2130 (hE : CoreArithmeticNs3512) (hB : WittSubspaceNs858) : PolynomialRingsNs794 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
