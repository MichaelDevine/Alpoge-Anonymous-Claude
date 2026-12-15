module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs630

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs630

theorem witt_mvpoly_poly_eq_lem_32 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end WittSubspaceNs630

theorem matrix_eq_lem_1810 : WittSubspaceNs630 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [coreArithmeticDef_2142, matrixDef_690, WittJetPolynomials.arithmeticAction, WittJetPolynomials.IsAbelianHeightsLePred24, Matrix.mulVec, dotProduct, ArtinGaloisNs1088.map, Fin.sum_univ_two]
  · simp [coreArithmeticDef_2142, matrixDef_690, WittJetPolynomials.arithmeticAction, WittJetPolynomials.IsAbelianHeightsLePred24, Matrix.mulVec, dotProduct, ArtinGaloisNs1088.map, Fin.sum_univ_two,
      WittSubspaceNs630.witt_mvpoly_poly_eq_lem_32]
    ring

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
