module
public import Proofs.WittSubspace.Arithmetic2PolyFinrankStruct

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville MvPolynomial NumberField

def FinrankLogNatDegStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogAbsDef_16 F

def PolyFinrankLinIndepStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogAbsDef_16 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, artinGaloisDef (f.coeff i) ≤ primitiveElementConstant d * discrLogAbsDef_16 F

def PolyFinrankLinIndepStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogAbsDef_16 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      artinGaloisDef Δ ≤ 4 * (d + 1) ^ 3 * discrLogAbsDef_16 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)

def PolyFinrankLinIndepStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * discrLogAbsDef_16 F →
    Δ ≠ 0 → artinGaloisDef Δ ≤ 4 * (d + 1) ^ 3 * discrLogAbsDef_16 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, artinGaloisDef (v a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * discrLogAbsDef_16 F

def IsMatrixLinearEqPred1432 : Prop := FinrankLogNatDegStruct → PolyFinrankLinIndepStruct4 → PolyFinrankLinIndepStruct → PolyFinrankLinIndepStruct2 → PolyFinrankStruct

end Arithmetic2
