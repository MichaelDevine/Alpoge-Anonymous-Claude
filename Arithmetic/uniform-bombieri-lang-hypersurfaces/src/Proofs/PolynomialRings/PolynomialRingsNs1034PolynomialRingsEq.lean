module
public import Proofs.AbelianHeights.PolynomialRingsNs1034LogHeightFinrank
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.EffectiveForm

def IsPolynomialRingsEqPred1694 : Prop := IsWittSubspaceEqZeroPred10 → ∀ G G' : ℕ → ℕ, Lift G G' → Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.IsMvpolyPolyFinrankLePred G →
  Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.IsInfPlaceFinPlaceLogHeightExistsPred G → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.PolynomialRingsNs1824 G → IsAbelianHeightsLePred96 G'

end Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
