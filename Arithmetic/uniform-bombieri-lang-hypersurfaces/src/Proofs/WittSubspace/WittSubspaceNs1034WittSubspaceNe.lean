module
public import Proofs.WittSubspace.WittSubspaceNs1034PolynomialRingsNs2130

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open NumberField

theorem witt_subspace_ne_zero_lem_114 : WittPrimeCoeffStruct := by
  intro F _ _ d p _ σ x mvpoly_poly_tot_deg_le_lem_206 hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [mvpoly_poly_tot_deg_le_lem_206 x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
