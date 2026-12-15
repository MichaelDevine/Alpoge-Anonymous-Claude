module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_eq_lem_250 : IsMvpolyPolyPrimeEqPred12 := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (threeSiteGhzOrWittVar p wittPrimeDef_4 (CoreArithmeticNs2718 p) i) = X (IsNormLePred22 i 0) := fun i => by
    show (threeSiteGhzOrWittVar p wittPrimeDef_4 (CoreArithmeticNs2718 p) i).coeff 0 = _
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, IsNormLePred22]
  show WittVector.constantCoeff (aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 (CoreArithmeticNs2718 p)) Φ) = lo p (mvpolyPolyMvpolyDef_204 p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, mvpolyPolyMvpolyDef_204]
  | add f g hf hg => simp only [map_add, mvpolyPolyMvpolyDef_204] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mvpolyPolyMvpolyDef_204, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end Arithmetic2.Roth.WittSubspaceNs1056
