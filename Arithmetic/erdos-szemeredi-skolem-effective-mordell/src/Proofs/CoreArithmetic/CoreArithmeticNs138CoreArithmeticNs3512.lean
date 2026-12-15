module
public import Proofs.WittSubspace.OneMatrixLinearNs108

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open Polynomial NumberField Arithmetic2.One Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

def CoreArithmeticNs3512 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def WittSubspaceNs858 : Prop :=
  PolynomialRingsNs2050 → FinrankCoeffProdStruct → PrimeCoeffNatDegStruct → CoeffNatDegStruct4 → CoreArithmeticNs3512 → ArtinGaloisNs2506

theorem polynomial_rings_eq_lem_2130 (hE : CoreArithmeticNs3512) (hB : WittSubspaceNs858) : PolynomialRingsNs794 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
