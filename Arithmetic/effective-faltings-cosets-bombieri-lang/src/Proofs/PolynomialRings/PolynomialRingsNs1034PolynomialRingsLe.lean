module
public import Proofs.AbelianHeights.PolynomialRingsNs1034LogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106

def IsPolynomialRingsLePred56 : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.IsWittSubspaceEqPred1426 lead → LogHeightFinrankStruct14 S lead d ε e C) → Arithmetic2.V.PolynomialRingsNs1034.ConvexMeasureNs48 S d ε e C

end Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
