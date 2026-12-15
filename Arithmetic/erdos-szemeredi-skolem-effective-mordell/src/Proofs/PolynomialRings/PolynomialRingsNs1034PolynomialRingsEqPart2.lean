module
public import Proofs.PolynomialRings.PolynomialRingsNs1034PolynomialRingsLe
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.AbelianHeights.WittSubspaceNs424MvpolyPolyFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.EffectiveForm

def IsPolynomialRingsEqPred514 : Prop := IsPolynomialRingsLePred56 → ∀ (G : ℕ → ℕ) (d : ℕ), CoreArithmeticNs3170 G → IsAbelianHeightsLePred96 G →
  IsMvpolyPolyFinrankNeZeroPred6 d (fun n => G (n + d)) (fun n => G (n + d))

end Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
