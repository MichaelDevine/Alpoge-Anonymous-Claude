module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}
def polynomialRingsDef_1114 (g M : ℕ) : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) → WittSubspaceStruct322 g :=
  fun o => algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
    (o.elim (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) (Sum.elim (matrixSumMatrixDef_10 M) (Sum.elim (combinatoricsGraphDef_520 M) (matrixDetDef_70 M))))

def polynomialRingsDef_1018 (g M : ℕ) : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => abelianHeightsDef_282 g) fun _ => g + 2))

abbrev polynomialRingsDef_278 (g M : ℕ) : Subalgebra ℚ (WittSubspaceStruct322 g) := Algebra.adjoin ℚ (Set.range (polynomialRingsDef_1114 g M))

abbrev polynomialRingsDef_1098 (g M : ℕ) : Subfield (WittSubspaceStruct322 g) := Subfield.closure (Set.range (polynomialRingsDef_1114 g M))

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
