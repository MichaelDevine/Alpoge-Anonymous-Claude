import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs976

theorem witt_prod_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef - WittVector.map C (θ v) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) *
        wittWittDef p K r m g₀ θ v := by
  simp only [wittWittMvpolyDef_4, wittWittDef, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, wittMvpolyPolyDef_36,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end WittSubspaceNs976

theorem witt_subspace_eq_lem_484 : WittSubspaceNs976 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [WittSubspaceNs976.witt_prod_eq_of_prime_lem, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) = t
  generalize threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef = b
  generalize threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
