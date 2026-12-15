module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

def MvpolyPolyDetStruct2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (mvpolyPolyMatrixDef_160 T ρ).det else 0

def IsPolynomialRingsEqPred1114 : Prop := MvpolyPolyDetStruct8 → MvpolyPolyDetStruct2 → PolynomialRingsNs266 →
  MvpolyPolySuppStruct4 → PolynomialRingsNs978 → IsMvpolyPolyPrimeExistsPred54

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
