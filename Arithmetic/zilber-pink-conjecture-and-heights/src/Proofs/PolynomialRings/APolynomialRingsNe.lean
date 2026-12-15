import Proofs.MatrixLinear.AMvpolyPoly726
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

theorem polynomial_rings_ne_zero_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : ArtinGaloisFramesNs r) :
    mvpolyPolyDef_868 p K r m y ≠ 0 := by
  have core_arithmetic_eq_lem_15176 : (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) :=
    WittSubspaceNs882.witt_coeff_le_lem_6 (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m))
  have hx : mvpolyPolyDef_868 p K r m y = (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y).coeff 0 ^ p ^ (matrixLinearDef_134 r m y - 1) := by
    simp only [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, aeval_X]
  rw [hx, core_arithmetic_eq_lem_15176]
  exact pow_ne_zero _ (X_ne_zero _)

theorem polynomial_rings_ne_zero_lem_318 : IsPrimeEqPred52 := by
  intro p _ r m g ArtinGaloisNs1088 h_step_hyp_42750 h
  have h0 : (mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (polynomial_rings_ne_zero_of_prime_lem_4 p _ r m _) (polynomial_rings_ne_zero_of_prime_lem_4 p _ r m _))
  exact mul_left_cancel₀ h0 h

end Arithmetic2.A
