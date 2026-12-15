import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.WittSubspace.PlaneModelCoeffNatDeg

namespace Arithmetic2.IntegralPoints

theorem mvpoly_poly_supp_mem_lem_78 : AbelianHeightsNs158 := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (PlaneModel.witt_subspace_le_of_log_coeff_lem hA hL ht).trans ?_
  nlinarith

end Arithmetic2.IntegralPoints
